"""Check all leading Gaussian-prime minors using integer arithmetic on a GPU."""
from argparse import ArgumentParser
import json
from math import isqrt
from pathlib import Path
from time import perf_counter

import numpy as np
import pyopencl as cl

from panel import panel_factor, reference_for


HERE = Path(__file__).resolve().parent


class Device:
    def __init__(self, prime):
        devices = [device for platform in cl.get_platforms()
                   for device in platform.get_devices(device_type=cl.device_type.GPU)]
        self.device = max(devices, key=lambda v: v.global_mem_size)
        self.context = cl.Context([self.device])
        self.queue = cl.CommandQueue(self.context)
        self.dtype = np.dtype(np.uint8 if prime <= 256 else np.uint16 if prime <= 65536 else np.uint32)
        storage = {1:'uchar',2:'ushort',4:'uint'}[self.dtype.itemsize]
        program = cl.Program(self.context, (HERE/'modular.cl').read_text(encoding='utf-8'))
        program.build(options=[f'-DMODULUS={prime}u',f'-DSTORAGE={storage}'])
        self.multiply = cl.Kernel(program, 'product')
        self.rectangle = cl.Kernel(program, 'rectangle')
        self.probes = cl.Kernel(program, 'probes')

    def allocate(self, count, dtype=None):
        itemsize = self.dtype.itemsize if dtype is None else np.dtype(dtype).itemsize
        return cl.Buffer(self.context, cl.mem_flags.READ_WRITE, itemsize*count)

    def upload(self, source, dtype=None):
        raw = np.ascontiguousarray(source, dtype=self.dtype if dtype is None else dtype)
        return cl.Buffer(self.context, cl.mem_flags.READ_WRITE | cl.mem_flags.COPY_HOST_PTR, hostbuf=raw)

    def copy(self, source, target, rows, cols):
        a, begin_a, lda = source
        b, begin_b, ldb = target
        self.rectangle(self.queue, (cols, rows), None, a, np.uint64(begin_a), np.int32(lda),
                       b, np.uint64(begin_b), np.int32(ldb), np.int32(rows), np.int32(cols))

    def gemm(self, left, right, out, m, n, k, subtract=False):
        a, offset_a, lda = left
        b, offset_b, ldb = right
        c, offset_c, ldc = out
        grid = (16*((n+63)//64), 8*((m+31)//32))
        self.multiply(self.queue, grid, (16,8), a, np.uint64(offset_a), np.int32(lda),
                      b, np.uint64(offset_b), np.int32(ldb), c, np.uint64(offset_c), np.int32(ldc),
                      np.int32(m), np.int32(n), np.int32(k), np.int32(subtract))


class Block:
    def __init__(self, dev, size, page, rows, parity):
        self.dev, self.n, self.page = dev, size, page
        self.pages = []
        for start in range(0, size, page):
            stop = min(start+page, size)
            storage = dev.allocate((stop-start)*size)
            self.pages.append(storage)
            for a in range(start, stop, 128):
                b = min(a+128, stop)
                packed = rows[parity+a:parity+b, :(size+7)//8]
                raw = np.unpackbits(packed, axis=1, bitorder='little')[:, :size]
                cl.enqueue_copy(dev.queue, storage, np.ascontiguousarray(raw, dtype=dev.dtype),
                                dst_offset=dev.dtype.itemsize*(a-start)*size)

    def view(self, row, col):
        return self.pages[row//self.page], (row%self.page)*self.n+col, self.n

    def test_product(self, vector, mode):
        out = self.dev.allocate(2*self.n,np.uint32)
        for i, storage in enumerate(self.pages):
            first = i*self.page
            length = min(self.page, self.n-first)
            self.dev.probes(self.dev.queue, (128*length,), (128,), storage, vector, out,
                            np.int32(self.n), np.int32(first), np.int32(mode))
        return out

    def permute_panel_rows(self, start, perm):
        size = len(perm)
        original = self.dev.allocate(size*self.n)
        # A pivot from the lookahead may lie on the other side of a storage page.
        for a, count in self.segments(start,size):
            self.dev.copy(self.view(a,0), (original,(a-start)*self.n,self.n), count, self.n)
        for i, src in enumerate(perm):
            if i != src:
                self.dev.copy((original,int(src)*self.n,self.n), self.view(start+i,0), 1, self.n)

    def segments(self, start, size):
        stop = start+size
        while start < stop:
            count = min(self.page-start%self.page,stop-start)
            yield start,count
            start += count

    def advance(self, start, end, li, ui, stripe):
        d = self.dev
        width, rest = end-start, self.n-end
        if rest == 0:
            return
        lower, upper = d.allocate(rest*width), d.allocate(width*rest)
        inv_l, inv_u = d.upload(li), d.upload(ui)
        d.gemm((inv_l,0,width), self.view(start,end), (upper,0,rest), width, rest, width)
        d.copy((upper,0,rest), self.view(start,end), width, rest)
        pos = end
        while pos < self.n:
            count = min(self.page-pos%self.page, self.n-pos)
            d.gemm(self.view(pos,start), (inv_u,0,width), (lower,(pos-end)*width,width), count, width, width)
            d.copy((lower,(pos-end)*width,width), self.view(pos,start), count, width)
            for a in range(pos, pos+count, stripe):
                nr = min(stripe, pos+count-a)
                d.gemm((lower,(a-end)*width,width), (upper,0,rest), self.view(a,end),
                       nr, rest, width, subtract=True)
            pos += count
        d.queue.finish()


def scan(config, dev, rows, parity):
    n, p, width = config.size, config.prime, config.panel
    begin = perf_counter()
    matrix = Block(dev,n,8*width,rows,parity)
    generator = np.random.default_rng(71524)
    probe = dev.upload(generator.integers(0,p,size=(n,2),dtype=np.uint32),np.uint32)
    expected = np.empty((n,2),dtype=np.uint32)
    cl.enqueue_copy(dev.queue, expected, matrix.test_product(probe,0))
    row_order = np.arange(n)
    known = reference_for(p,parity,n)
    residues = []
    excluded = set()
    det = 1
    for start in range(0,n,width):
        end = min(start+width,n)
        k = end-start
        height = min(n-start,k+config.lookahead)
        diagonal = dev.allocate(height*k)
        for a,count in matrix.segments(start,height):
            dev.copy(matrix.view(a,start), (diagonal,(a-start)*k,k), count, k)
        raw = np.empty((height,k),dtype=dev.dtype)
        cl.enqueue_copy(dev.queue, raw, diagonal)
        square = raw.astype(np.int64)
        perm, signed_pivots, li, ui, affected = panel_factor(square,p,start,15-parity,
                                                             allow_later_swaps=config.lookahead>0)
        excluded.update(affected)
        if np.any(perm != np.arange(height)):
            matrix.permute_panel_rows(start,perm)
            row_order[start:start+height] = row_order[start+perm]
        for i,pivot in enumerate(signed_pivots,start+1):
            det = det*pivot % p
            if i >= 15-parity and i not in excluded:
                order = 2*i+parity
                if order in known and det != known[order]:
                    raise ArithmeticError(f'Independent CPU residue disagrees at order {order}')
                residues.append((order,det))
        dev.copy((dev.upload(square[:k]),0,k), matrix.view(start,start), k, k)
        matrix.advance(start,end,li,ui,config.stripe)
        if start == 0 or end == n or (start//width+1)%10 == 0:
            print(f'parity {parity}, checked block {end}/{n}, {perf_counter()-begin:.1f} s',flush=True)
    final = matrix.test_product(matrix.test_product(probe,1),2)
    actual = np.empty_like(expected)
    cl.enqueue_copy(dev.queue,actual,final)
    if not np.array_equal(actual,expected[row_order]):
        raise ArithmeticError('The L and U factors fail the original matrix-vector tests')
    skipped = sorted(2*i+parity for i in excluded if i>=15-parity)
    if len(residues)+len(skipped) != n-(15-parity)+1 or any(value == 0 for _,value in residues):
        raise ArithmeticError('The leading-minor list is incomplete or contains a zero residue')
    stem = f'parity-{parity}-m{n}-p{p}'
    target = config.out/(stem+'.txt')
    temp = target.with_suffix('.partial')
    temp.write_text(''.join(f'{order} {value}\n' for order,value in residues),encoding='ascii')
    temp.replace(target)
    report = dict(block_size=n,parity=parity,modulus=p,orders=len(residues),
                  checked_previous_orders=sum(order in known for order,_ in residues),zero_residues=0,product_tests=2,
                  seconds=perf_counter()-begin,panel=width,stripe=config.stripe,
                  excluded_orders=skipped,lookahead=config.lookahead,storage_bytes=dev.dtype.itemsize,
                  device=dev.device.name,driver=dev.device.driver_version,numpy=np.__version__,
                  pyopencl=cl.VERSION_TEXT)
    (config.out/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print({**report,'excluded_orders':len(skipped)},flush=True)
    return matrix


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('input',type=Path)
    cli.add_argument('--input-size',type=int,required=True)
    cli.add_argument('--size',type=int,required=True)
    cli.add_argument('--out',type=Path,required=True)
    cli.add_argument('--prime',type=int,default=1000003)
    cli.add_argument('--panel',type=int,default=256)
    cli.add_argument('--stripe',type=int,default=512)
    cli.add_argument('--lookahead',type=int,default=0,
                     help='allow row exchanges within the panel and this many following rows, excluding crossed prefixes')
    cli.add_argument('--parity',type=int,choices=(0,1))
    config = cli.parse_args()
    p, n = config.prime,config.size
    if not (15 <= n <= config.input_size <= 100000 and config.panel >= 15 and config.stripe > 0 and config.lookahead>=0):
        cli.error('Invalid input or arithmetic panel size')
    if p < 3 or any(p%q == 0 for q in range(2,isqrt(p)+1)):
        cli.error('The residue modulus must be prime')
    if max(n,config.panel)*(p-1)**2+p >= 2**63 or 2*p >= 2**32:
        cli.error('Integer products would exceed the accumulator bounds')
    stride = (config.input_size+7)//8
    if config.input.stat().st_size != (config.input_size+1)*stride:
        cli.error('Wrong length for a shared packed prime matrix')
    rows = np.memmap(config.input,mode='r',dtype=np.uint8,shape=(config.input_size+1,stride))
    config.out.mkdir(parents=True,exist_ok=True)
    dev = Device(p)
    for parity in ([0,1] if config.parity is None else [config.parity]):
        scan(config,dev,rows,parity)


if __name__ == '__main__':
    main()
