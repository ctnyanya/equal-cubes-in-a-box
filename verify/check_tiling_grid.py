"""Tiling check 1: paint the cells. Every cell must be painted exactly once. Reads the JSON file."""
import json,sys,collections
d=json.load(open(sys.argv[1])); A,B,C=d['box']; paint=collections.Counter(); num=collections.Counter()
for c in d['cubes']:
    s=c['size']; num[s]+=1
    for i in range(s):
        for j in range(s):
            for l in range(s): paint[c['x']+i,c['y']+j,c['z']+l]+=1
want={(x,y,z) for x in range(A) for y in range(B) for z in range(C)}
assert set(paint)==want and set(paint.values())=={1}
assert set(num)==set(range(1,max(num)+1)) and set(num.values())=={d['k']}
print('check 1 passed: box',A,'x',B,'x',C,'with',len(want),'cells, each covered exactly once; cubes per size',dict(sorted(num.items())))
