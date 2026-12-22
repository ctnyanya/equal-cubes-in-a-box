// Tiling check 2: no grid. Every cube lies inside the box, every two cubes are separated along some axis, and the volumes add up. Reads the CSV file.
const fs=require('fs'); const [f,A,B,C]=[process.argv[2],...process.argv.slice(3).map(Number)];
const c=fs.readFileSync(f,'utf8').trim().split('\n').slice(1).map(r=>r.split(',').map(Number)); const D=[A,B,C];
let vol=0,pairs=0; const n={};
for(const [s,...p] of c){ n[s]=(n[s]||0)+1; vol+=s**3; if(!p.every((v,i)=>Number.isInteger(v)&&v>=0&&v+s<=D[i])) throw 'outside the box'; }
for(let i=0;i<c.length;i++)for(let j=0;j<i;j++){ pairs++; const [s,...p]=c[i],[t,...q]=c[j];
  if(![0,1,2].some(a=>p[a]+s<=q[a]||q[a]+t<=p[a])) throw 'overlap '+i+' '+j; }
if(vol!==A*B*C) throw 'wrong volume'; console.log('check 2 passed:',c.length,'cubes,',pairs,'pairs disjoint, volume',vol,'=',A*B*C,'cubes per size',JSON.stringify(n));
