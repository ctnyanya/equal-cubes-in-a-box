"""Check every small claim used in PROOF.md by enumeration, with integers only."""
import sys,os,itertools
win=lambda S,L,s:min(sum(p in S for p in range(i,i+s)) for i in range(1,L-s+2))
# Step 1: the volume inequalities
for a,sizes in ((7,(1,2,3)),(6,(1,2)),(5,(1,))): assert 16*(a-4)>sum(s**3 for s in sizes)
assert 9>1
print('step 1 passed: sides 4, 5, 6, 7 are impossible')
# Step 2
R={3,4,7,8}; assert win(R,10,3)==1 and win(R,10,4)==2 and 9*1+16*2>100*len(R)//10
print('step 2 passed: side 10 needs 41k red cells but has only 40k')
# Step 3: brute-force list of boxes
left=[]; total=0
for k in range(1,24):
    V=100*k
    for a in range(4,V+1):
        if a**3>V: break
        for b in range(a,V+1):
            if a*b*b>V: break
            if V%(a*b)==0:
                total+=1; box=(a,b,V//a//b)
                if min(box)>=8 and 10 not in box: left.append((k,box))
assert left==[(16,(8,8,25)),(18,(8,9,25)),(18,(8,15,15)),(22,(8,11,25))]
print('step 3 passed:',total,'boxes for k<=23, remaining',left)
# Step 4
R={3,6}; assert win(R,8,3)==1 and win(R,8,4)==1 and (9+16)*8==100*len(R)
print('step 4 passed: side 8 needs 25k red cells and has exactly 25k')
# Step 5: splitting lines into segments
seg=lambda L:[(u,v) for u in range(L//3+1) for v in range(L//4+1) if 3*u+4*v==L]
assert seg(8)==[(0,2)] and seg(9)==[(3,0)] and seg(11)==[(1,2)] and 3*25%9 and seg(15)==[(1,3),(5,0)]
assert [(u,v) for u in range(26) for v in range(15) if 9*u+16*v==225]==[(9,9),(25,0)]
# all tilings of 15x15 by nine 3x3 and nine 4x4 squares: the 3x3 squares always cover a cross of width 3
N=15; g=[[0]*N for _ in range(N)]; shapes={}; cnt=0
def rec(p,u,v):
    global cnt
    while p<N*N and g[p//N][p%N]: p+=1
    if p==N*N:
        cnt+=1; H=frozenset((r,c) for r in range(N) for c in range(N) if g[r][c]==3); shapes[H]=shapes.get(H,0)+1; return
    r,c=divmod(p,N)
    for s,m in ((3,u),(4,v)):
        if m and r+s<=N and c+s<=N and all(not g[r][c+j] for j in range(s)):
            for i in range(s):
                for j in range(s): g[r+i][c+j]=s
            rec(p+s,u-(s==3),v-(s==4))
            for i in range(s):
                for j in range(s): g[r+i][c+j]=0
rec(0,9,9)
for H in shapes:
    rows=[r for r in range(N) if all((r,c) in H for c in range(N))]; cols=[c for c in range(N) if all((r,c) in H for r in range(N))]
    assert len(rows)==len(cols)==3 and rows[2]-rows[0]==2 and cols[2]-cols[0]==2
    assert H=={(r,c) for r in range(N) for c in range(N) if r in rows or c in cols}
    mid={(rows[1],c) for c in range(N)}|{(r,cols[1]) for r in range(N)}; assert len(mid)==29<36
    for r,c in itertools.product(range(N-1),repeat=2):
        q={(r,c),(r+1,c),(r,c+1),(r+1,c+1)}
        if q<=H: assert len(q&mid)>=2
print('step 5 passed: 15x15 has',cnt,'such tilings, all with a cross of width 3; centre lines have 29 < 36 cells')
