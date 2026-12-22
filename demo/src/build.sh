#!/bin/sh
# Rebuild ../index.html (one self-contained file with three.js inside). Needs node, npm and python3.
set -e; cd "$(dirname "$0")"; T=$(mktemp -d); (cd "$T" && npm init -y >/dev/null && npm i three@0.188.0 esbuild >/dev/null)
cp main.js "$T/main.js"; (cd "$T" && npx esbuild main.js --bundle --minify --format=iife --legal-comments=inline --outfile=out.js --log-level=warning)
python3 - "$T/out.js" <<'P'
import sys,json,csv
t=open('template.html',encoding='utf-8').read(); d=json.load(open('../../data/tiling-24.json')); B=[]
for r in csv.DictReader(open('../../data/boxes.csv')):
    if int(r['k'])<24:
        b=[int(x) for x in r['box'].split('x')]; B.append({'k':int(r['k']),'b':b,'r':1 if min(b)<8 else 2 if 10 in b else 3})
js=open(sys.argv[1],encoding='utf-8').read().replace('</script','<\\/script')
open('../index.html','w',encoding='utf-8').write(t.replace('/*DATA*/',json.dumps({'cubes':d['cubes'],'boxes':B},separators=(',',':'))).replace('/*JS*/',js))
P
