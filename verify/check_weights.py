"""Check the weights used in the appendix of PROOF.md and in the Lean files (integers only).
For each box: recompute the least weight covered by a cube of each side, over all positions, and compare the
weight needed by k sets with the total weight of the box."""
def least(w,n):
    return [min(sum(w[x:x+s]) for x in range(len(w)-s+1)) for s in range(1,n+1)]
def marks(length,*pos): return [int(i in pos) for i in range(1,length+1)]

def boxes(n,k,low):
    V=k*sum(s**3 for s in range(1,n+1))
    return [(a,b,V//(a*b)) for a in range(low,V+1) if a**3<=V for b in range(a,V+1) if a*b*b<=V and V%(a*b)==0]

# One side: need sum s^2 * least(s) per set; available total * (volume of a set) / side.
ONE={4:{4:[0,1,1,0],5:[0,1,1,1,0],6:[0,0,1,1,0,0],7:[0,0,0,1,0,0,0],10:[0,0,1,1,0,0,1,1,0,0]},
     5:{5:[0,0,1,0,0],6:[0,0,1,1,0,0],7:[0,0,0,1,0,0,0],8:[0,0,0,1,1,0,0,0],9:[0,1,1,0,2,0,1,1,0],10:[0,0,1,1,0,0,1,1,0,0],
        11:[0,0,0,1,0,0,0,1,0,0,0],12:[0,0,1,1,1,0,0,1,1,1,0,0],16:[0,1,1,1,1,0,1,1,1,1,0,1,1,1,1,0]}}
for n in ONE:
    V=sum(s**3 for s in range(1,n+1))
    for a,w in ONE[n].items():
        assert len(w)==a; m=least(w,n); need=sum(s*s*m[s-1] for s in range(1,n+1))
        assert need*a>V*sum(w); print(f'sides 1-{n}, box side {a}: weights {w}, least {m}, a set needs {need} > {V*sum(w)/a:.2f}')

# Two sides 8 x b for sides 1-4.
odd=[0,1]*7+[0]; even=[2,0]*7+[2]
TWO={8:[marks(8,3,6) if x in (3,6) else [0]*8 for x in range(1,9)], 9:[marks(9,2,3,4,6,7,8) if x in (3,6) else [0]*9 for x in range(1,9)],
     11:[marks(11,3,6,9) if x in (3,6) else [0]*11 for x in range(1,9)], 15:[even if x in (3,6) else odd for x in range(1,9)]}
for b,w in TWO.items():
    m=[min(sum(w[x+i][y+j] for i in range(s) for j in range(s)) for x in range(9-s) for y in range(b-s+1)) for s in (1,2,3,4)]
    need=sum(s*m[s-1] for s in (1,2,3,4)); T=sum(map(sum,w)); assert need*8*b>100*T
    print(f'sides 1-4, cross-section 8x{b}: least {m} per layer, a set needs {need} > {100*T/(8*b):.2f}')

# Three sides for sides 1-5: products of marks along the axes.
q=(4,8,12); P=lambda n:marks(n,*q)
THREE={(13,15,15):(marks(13,3,4,5,7,9,10,11),P(15),P(15)),(14,15,15):(P(14),P(15),P(15)),(15,15,15):(P(15),P(15),P(15)),
       (15,15,17):(P(15),P(15),marks(17,3,4,5,8,9,10,13,14,15))}
for b,(p,r,t) in THREE.items():
    k=b[0]*b[1]*b[2]//225; m=[x*y*z for x,y,z in zip(least(p,5),least(r,5),least(t,5))]; T=sum(p)*sum(r)*sum(t); assert k*sum(m)>T
    print(f'sides 1-5, box {b}, k={k}: least {m}, needs {k*sum(m)} > {T}')

# Nothing else is left.
left=[(k,b) for k in range(1,18) for b in boxes(5,k,5) if not set(b)&set(ONE[5])]
assert {b for _,b in left}==set(THREE); print('sides 1-5, k<=17: boxes left after the one-side weights:',left)
left=[(k,b) for k in range(1,25) for b in boxes(4,k,4) if not set(b)&set(ONE[4])]
rest=[(k,b) for k,b in left if not (b[0]==8 and set(b[1:])&set(TWO))]
assert rest==[(24,(8,12,25))]; print('sides 1-4, k<=24: left after one side:',left,'; after 8 x b:',rest)
