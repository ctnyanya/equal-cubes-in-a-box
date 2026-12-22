"""Method 1: exhaustive search with the CP-SAT solver (pip install ortools).
One 0/1 variable per position of every cube of side >= 2; each cell is covered at most once; exactly k cubes of each size.
Since the volumes agree, exactly k cells stay empty, and the unit cubes fill them. No problem-specific pruning is used.
Usage: cpsat.py n k a b c time_limit_seconds threads [output.jsonl]"""
import sys,time,json
from ortools.sat.python import cp_model
n,k,A,B,C,T,W=map(int,sys.argv[1:8])
assert A*B*C==k*sum(i**3 for i in range(1,n+1))
m=cp_model.CpModel(); cov={}; cnt={}; pos=[]
for s in range(2,n+1):
    cnt[s]=[]
    for x in range(A-s+1):
        for y in range(B-s+1):
            for z in range(C-s+1):
                v=m.NewBoolVar(''); cnt[s].append(v); pos.append((s,x,y,z,v))
                for i in range(s):
                    for j in range(s):
                        for l in range(s): cov.setdefault((x+i,y+j,z+l),[]).append(v)
for L in cov.values(): m.AddAtMostOne(L)
for s in cnt: m.Add(sum(cnt[s])==k)
S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=T; S.parameters.num_workers=W
t=time.time(); r=S.StatusName(S.Solve(m)); r={'OPTIMAL':'feasible','FEASIBLE':'feasible','INFEASIBLE':'infeasible'}.get(r,'undecided')
o={'n':n,'k':k,'box':[A,B,C],'result':r,'seconds':round(time.time()-t,1)}
if r=='feasible':
    P=[(s,x,y,z) for s,x,y,z,v in pos if S.Value(v)]
    F={(x+i,y+j,z+l) for s,x,y,z in P for i in range(s) for j in range(s) for l in range(s)}
    P+=[(1,x,y,z) for x in range(A) for y in range(B) for z in range(C) if (x,y,z) not in F]; o['cubes']=P
print(n,k,A,B,C,r,o['seconds'],flush=True)
if len(sys.argv)>8: open(sys.argv[8],'a').write(json.dumps(o)+'\n')
