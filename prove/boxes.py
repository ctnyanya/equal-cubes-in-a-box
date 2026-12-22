"""List every integer box a <= b <= c that k cubes of each side 1..n could fill (volume and minimum side only).
Usage: boxes.py n k_low k_high   (prints lines "n k a b c")"""
import sys
def boxes(n,k):
    V=k*sum(s**3 for s in range(1,n+1)); out=[]
    for a in range(n,V+1):
        if a**3>V: break
        if V%a: continue
        W=V//a
        for b in range(a,W+1):
            if b*b>W: break
            if W%b==0: out.append((a,b,W//b))
    return out
if __name__=='__main__':
    n,lo,hi=map(int,sys.argv[1:4])
    for k in range(lo,hi+1):
        for b in boxes(n,k): print(n,k,*b)
