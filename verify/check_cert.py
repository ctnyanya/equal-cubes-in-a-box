"""Method 2 (checking part): exact integer arithmetic only, no solver.
For every box, enumerate every position of every cube, recompute the minimum covered weight y_s for each size s,
and check that k * sum(y_s) > total weight. Then k disjoint cubes of each size cannot fit into the box.
Usage: check_cert.py certificates.jsonl[.gz] [v]     (v prints one line per box)"""
import sys,json,gzip
def check(n,k,box,w):
    A,B,C=box
    assert A*B*C==k*sum(s**3 for s in range(1,n+1))
    assert len(w)==A and all(len(p)==B and all(len(r)==C for r in p) for p in w)
    assert all(type(v) is int and v>=0 for p in w for r in p for v in r)
    S=[[[0]*(C+1) for _ in range(B+1)] for _ in range(A+1)]      # 3D prefix sums
    for x in range(A):
        for y in range(B):
            t=0
            for z in range(C):
                t+=w[x][y][z]; S[x+1][y+1][z+1]=S[x][y+1][z+1]+S[x+1][y][z+1]-S[x][y][z+1]+t
    def cube(x,y,z,s):
        X,Y,Z=x+s,y+s,z+s
        return S[X][Y][Z]-S[x][Y][Z]-S[X][y][Z]-S[X][Y][z]+S[x][y][Z]+S[x][Y][z]+S[X][y][z]-S[x][y][z]
    y_=[min(cube(x,y,z,s) for x in range(A-s+1) for y in range(B-s+1) for z in range(C-s+1)) for s in range(1,n+1)]
    return y_,k*sum(y_),S[A][B][C]
if __name__=='__main__':
    ok=bad=0; none=[]
    for line in (gzip.open(sys.argv[1],'rt') if sys.argv[1].endswith('.gz') else open(sys.argv[1])):
        d=json.loads(line)
        if d['w'] is None: none.append((d['n'],d['k'],*d['box'])); continue
        y,need,tot=check(d['n'],d['k'],d['box'],d['w'])
        if need>tot: ok+=1
        else: bad+=1; print('INVALID certificate',d['k'],d['box'])
        if len(sys.argv)>2: print(f"k={d['k']} {'×'.join(map(str,d['box']))} minimum weights {y}: needs {need} > total {tot}")
    print('valid certificates:',ok,' invalid:',bad,' without certificate:',none)
