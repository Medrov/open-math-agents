// Integer-only rectangular products for the two prime-indicator blocks.
typedef STORAGE word;

__kernel void rectangle(__global const word *a, ulong a0, int lda,
                        __global word *b, ulong b0, int ldb, int rows, int cols) {
    const int j = get_global_id(0), i = get_global_id(1);
    if (i < rows && j < cols)
        b[b0 + (ulong)i*ldb + j] = a[a0 + (ulong)i*lda + j];
}

__kernel __attribute__((reqd_work_group_size(16,8,1)))
void product(__global const word *a, ulong a0, int lda,
             __global const word *b, ulong b0, int ldb,
             __global word *c, ulong c0, int ldc,
             int rows, int cols, int depth, int subtract) {
    const int x = get_local_id(0), y = get_local_id(1), lane = 16*y+x;
    const int tile_i = 32*get_group_id(1), tile_j = 64*get_group_id(0);
    __local uint aa[32][17], bb[16][64];
    ulong acc[4][4] = {{0}};
    for (int base = 0; base < depth; base += 16) {
        for (int t=lane; t<32*16; t+=128) {
            const int i=t/16, k=t%16;
            aa[i][k] = tile_i+i<rows && base+k<depth ? a[a0+(ulong)(tile_i+i)*lda+base+k] : 0;
        }
        for (int t=lane; t<16*64; t+=128) {
            const int k=t/64, j=t%64;
            bb[k][j] = base+k<depth && tile_j+j<cols ? b[b0+(ulong)(base+k)*ldb+tile_j+j] : 0;
        }
        barrier(CLK_LOCAL_MEM_FENCE);
        #pragma unroll
        for (int k=0; k<16; ++k) {
            #pragma unroll
            for (int i=0; i<4; ++i) {
                const uint l=aa[y+8*i][k];
                #pragma unroll
                for (int j=0; j<4; ++j) acc[i][j]+=(ulong)l*bb[k][x+16*j];
            }
        }
        barrier(CLK_LOCAL_MEM_FENCE);
    }
    #pragma unroll
    for (int i=0; i<4; ++i) {
        const int row=tile_i+y+8*i;
        #pragma unroll
        for (int j=0; j<4; ++j) {
            const int col=tile_j+x+16*j;
            if (row<rows && col<cols) {
                const ulong pos=c0+(ulong)row*ldc+col;
                const uint r=acc[i][j] % MODULUS;
                c[pos]=subtract ? (c[pos]>=r ? c[pos]-r : c[pos]+MODULUS-r) : r;
            }
        }
    }
}

__kernel __attribute__((reqd_work_group_size(128,1,1)))
void probes(__global const word *a, __global const uint *v, __global uint *out,
            int n, int first, int mode) {
    const int rel=get_group_id(0), row=first+rel, lane=get_local_id(0);
    const int from=mode==1 ? row : 0, until=mode==2 ? row : n;
    ulong x=0, y=0;
    for (int j=from+lane; j<until; j+=128) {
        const uint entry=a[(ulong)rel*n+j];
        x+=(ulong)entry*v[2*j];
        y+=(ulong)entry*v[2*j+1];
    }
    __local ulong sums[2][128];
    sums[0][lane]=x; sums[1][lane]=y;
    barrier(CLK_LOCAL_MEM_FENCE);
    for (int step=64; step; step/=2) {
        if (lane<step) {
            sums[0][lane]+=sums[0][lane+step];
            sums[1][lane]+=sums[1][lane+step];
        }
        barrier(CLK_LOCAL_MEM_FENCE);
    }
    if (lane==0) {
        out[2*row]=(sums[0][0]+(mode==2 ? v[2*row] : 0)) % MODULUS;
        out[2*row+1]=(sums[1][0]+(mode==2 ? v[2*row+1] : 0)) % MODULUS;
    }
}
