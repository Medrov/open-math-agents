"""Extend the independent modular search beyond order 100001 using one-byte fields."""
import argparse
import gzip
import hashlib
import json
import subprocess
import sys
from pathlib import Path


HERE = Path(__file__).resolve().parent


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('input',type=Path)
    cli.add_argument('--input-size',type=int,required=True)
    cli.add_argument('--out',type=Path,required=True)
    args = cli.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    prior = gzip.decompress((HERE/'residues-100001.txt.gz').read_bytes())
    expected = json.loads((HERE/'results-100001.json').read_text())
    if hashlib.sha256(prior).hexdigest() != expected['uncompressed_sha256']:
        raise ValueError('The reference file has changed')
    certificates = {int(n):(1000003,int(v)) for n,v in (line.split() for line in prior.splitlines())}
    end = 2*args.input_size+1
    if not 100001 < end <= 200001:
        cli.error('The matrix must extend the checked reference interval up to at most 200001')
    results = []
    for p in (251,241,239,233,229):
        for parity in (0,1):
            missing = [n for n in range(100002+parity,end+1,2) if n not in certificates]
            if not missing:
                continue
            size = min(args.input_size,missing[-1]//2+8)
            stem = f'parity-{parity}-m{size}-p{p}'
            print(f'Checking modulus {p}, parity {parity}, {len(missing)} outstanding orders',flush=True)
            call = [sys.executable,'-B',str(HERE/'search_opencl.py'),str(args.input),
                    '--input-size',str(args.input_size),'--size',str(size),'--out',str(args.out),
                    '--prime',str(p),'--lookahead','8','--parity',str(parity)]
            run = subprocess.run(call,check=False)
            if run.returncode:
                results.append(dict(prime=p,parity=parity,block_size=size,returncode=run.returncode))
                continue
            report = json.loads((args.out/(stem+'.json')).read_text())
            body = (args.out/(stem+'.txt')).read_bytes()
            values = {int(n):int(v) for n,v in (line.split() for line in body.splitlines())}
            if report['product_tests'] != 2 or report['orders'] != len(values):
                raise ValueError('Incomplete multiplication audit')
            excluded = set(report['excluded_orders'])
            expected_orders = set(range(30-parity,2*size+parity+1,2))
            if set(values) != expected_orders - excluded or any(v<=0 or v>=p for v in values.values()):
                raise ValueError('The declared pivot intervals do not match the certified residues')
            for order in missing:
                if order in values:
                    certificates[order] = p,values[order]
            results.append(dict(prime=p,parity=parity,block_size=size,returncode=0,
                                certified=len(values),excluded=len(excluded),seconds=report['seconds'],
                                residue_file_sha256=hashlib.sha256(body).hexdigest(),product_tests=2,
                                device=report['device'],driver=report['driver'],pyopencl=report['pyopencl']))
            print(f'Covered {len(certificates)} out of {end-28} orders',flush=True)
        if len(certificates) == end-28:
            break
    gaps = [order for order in range(29,end+1) if order not in certificates]
    raw = ''.join(f'{n} {p} {v}\n' for n,(p,v) in sorted(certificates.items())).encode('ascii')
    (args.out/f'certificates-{end}.txt.gz').write_bytes(gzip.compress(raw,compresslevel=9,mtime=0))
    record = dict(status='independent modular computation outside Lean',interval=[29,end],
                  verified=len(certificates),reference_last_order=100001,missing=gaps,runs=results,
                  columns=['original order','prime modulus','nonzero parity-block determinant residue'],
                  uncompressed_sha256=hashlib.sha256(raw).hexdigest())
    (args.out/f'results-{end}.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf-8')
    if gaps:
        raise SystemExit(f'{len(gaps)} unresolved orders; see results-{end}.json')


if __name__ == '__main__':
    main()
