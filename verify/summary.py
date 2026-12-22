"""Combine the written reason, the exhaustive search result and the certificate check into ../data/boxes.csv,
and check that the two methods agree on every box."""
import json,os,sys
d=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[d,os.path.join(d,'..','prove')]
from check_cert import check
from boxes import boxes
D=os.path.join(d,'..','data'); key=lambda o:(o['k'],*o['box'])
cp={key(o):o for o in map(json.loads,open(D+'/cpsat-results.jsonl'))}; ce={key(o):o for o in map(json.loads,open(D+'/certificates.jsonl'))}
out=['k,box,reason in PROOF.md,exhaustive search,seconds,certificate minimum weights (sides 1-4),certificate needs,certificate total,conclusion']; no=yes=0
for k in range(1,25):
    for b in boxes(4,k):
        t=(k,*b); small=[x for x in b if x<8]
        why='' if k==24 and b==(8,12,25) else f'Step 1: side {small[0]}' if small else 'Step 2: side 10' if 10 in b else 'Step 5' if k<24 else 'computer only'
        r=cp[t]['result']; assert r in('feasible','infeasible')
        if t in ce:
            y,need,tot=check(4,k,b,ce[t]['w']); assert need>tot and r=='infeasible'; no+=1; c=[' '.join(map(str,y)),need,tot]
        else: assert r=='feasible'; yes+=1; c=['','','']
        out.append(','.join(map(str,[k,'x'.join(map(str,b)),why,r,cp[t]['seconds'],*c,'possible' if r=='feasible' else 'impossible'])))
assert len(cp)==no+yes and len(ce)==no
open(D+'/boxes.csv','w').write('\n'.join(out)+'\n'); print(no+yes,'boxes; both methods say impossible:',no,'; possible:',yes,'; boxes with k<=23, all impossible:',sum(1 for t in cp if t[0]<24))
