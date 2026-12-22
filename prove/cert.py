"""Method 2 (search part): look for an integer weight certificate for a box.
Give every cell a non-negative integer weight w. Let y_s be the smallest total weight covered by a cube of side s in any position.
If k * sum(y_s) > total weight of the box, the tiling is impossible.
This script only finds candidates with floating-point linear programming (pip install numpy scipy);
../verify/check_cert.py re-checks them with exact integers.
Usage: cert.py n k a b c output.jsonl"""
import sys,itertools,json,math
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
def find(n,k,D):
    perms=[p for p in itertools.permutations(range(3)) if tuple(D[i] for i in p)==D]
    canon=lambda p,e:min(tuple(min(p[i],D[i]-e-p[i]) for i in pr) for pr in perms)
    cl={}; size=[]; cid=np.zeros(D,int)
    for c in itertools.product(*map(range,D)):
        r=canon(c,1)
        if r not in cl: cl[r]=len(cl); size.append(0)
        cid[c]=cl[r]; size[cl[r]]+=1
    N=len(cl); R=[];C=[];X=[];m=0; seen=set()
    for s in range(1,n+1):
        for p in itertools.product(*[range(d-s+1) for d in D]):
            r=canon(p,s)
            if (s,r) in seen: continue
            seen.add((s,r)); u,q=np.unique(cid[r[0]:r[0]+s,r[1]:r[1]+s,r[2]:r[2]+s],return_counts=True)
            R+= [m]*(len(u)+1); C+=list(u)+[N+s-1]; X+=list(-q)+[1]; m+=1
    M=coo_matrix((X,(R,C)),shape=(m,N+n)).tocsr()
    r=linprog(np.array(size+[-k]*n,float),A_ub=M,b_ub=np.zeros(m),bounds=[(0,1)]*N+[(0,None)]*n,method='highs')
    if r.x is None or -r.fun<1e-6: return None
    f=[Fraction(float(v)).limit_denominator(400) for v in r.x[:N]]
    q=math.lcm(*[t.denominator for t in f]); return (np.array([int(t*q) for t in f],dtype=object)[cid]).tolist()
if __name__=='__main__':
    n,k,A,B,C=map(int,sys.argv[1:6]); w=find(n,k,(A,B,C))
    open(sys.argv[6],'a').write(json.dumps({'n':n,'k':k,'box':[A,B,C],'w':w},separators=(',',':'))+'\n')
    if w is None: print('no certificate',n,k,A,B,C,flush=True)
