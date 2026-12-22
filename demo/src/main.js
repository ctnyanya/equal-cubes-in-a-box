import * as THREE from 'three';
import {OrbitControls} from 'three/examples/jsm/controls/OrbitControls.js';
import {RoundedBoxGeometry} from 'three/examples/jsm/geometries/RoundedBoxGeometry.js';
const $=s=>document.querySelector(s), data=JSON.parse($('#data').textContent);
const COL={4:'#2a5ea8',3:'#1a9c86',2:'#e59a1f',1:'#8c6bb8'}, RED='#d8392b';
const stage=$('#stage'), R=new THREE.WebGLRenderer({antialias:true,preserveDrawingBuffer:true});
R.setClearColor('#eef0ee'); R.shadowMap.enabled=true; R.shadowMap.type=THREE.PCFSoftShadowMap; stage.append(R.domElement);
const cam=new THREE.PerspectiveCamera(28,1,1,400), ctl=new OrbitControls(cam,R.domElement); ctl.enableDamping=true; ctl.maxPolarAngle=1.62;
function light(s,r){ s.add(new THREE.HemisphereLight('#ffffff','#aeb6bb',2.0)); const d=new THREE.DirectionalLight('#fff',2.1); d.position.set(-14,34,24); d.castShadow=true; d.shadow.mapSize.set(2048,2048);
  Object.assign(d.shadow.camera,{left:-r,right:r,top:r,bottom:-r,near:1,far:120}); d.shadow.bias=-.0004; d.shadow.normalBias=.03; s.add(d);
  const g=new THREE.Mesh(new THREE.PlaneGeometry(400,400),new THREE.ShadowMaterial({opacity:.16})); g.rotation.x=-Math.PI/2; g.position.y=-.02; g.receiveShadow=true; s.add(g); return g; }
function face(col,txt){ const c=document.createElement('canvas'); c.width=c.height=256; const x=c.getContext('2d'); x.fillStyle=col; x.fillRect(0,0,256,256);
  if(txt){x.fillStyle='rgba(255,255,255,.9)'; x.font='700 118px Arial,sans-serif'; x.textAlign='center'; x.textBaseline='middle'; x.fillText(txt,128,136);} const t=new THREE.CanvasTexture(c); t.colorSpace=THREE.SRGBColorSpace; t.anisotropy=8; return t; }
// ---------- scene 1: the tiling. Box 8 (height) x 12 (depth) x 25 (length)
const S1=new THREE.Scene(); light(S1,26);
const order=[...data.cubes].sort((a,b)=>b.size-a.size||a.z-b.z||a.x-b.x||a.y-b.y), geo={}, mat={};
for(const s of [1,2,3,4]){ geo[s]=new RoundedBoxGeometry(s-.05,s-.05,s-.05,3,.07+.02*s); mat[s]=new THREE.MeshStandardMaterial({map:face(COL[s],String(s)),roughness:.62}); }
const M=order.map(c=>{ const m=new THREE.Mesh(geo[c.size],mat[c.size]); m.castShadow=m.receiveShadow=true; const h=c.size/2; m.home=new THREE.Vector3(c.z+h-12.5,c.x+h,c.y+h-6); S1.add(m); return m; });
const frame=new THREE.LineSegments(new THREE.EdgesGeometry(new THREE.BoxGeometry(25,8,12)),new THREE.LineBasicMaterial({color:'#5b6672'})); frame.position.y=4; S1.add(frame);
let prog=96, playing=false, boom=0, tab=1;
function place(){ M.forEach((m,i)=>{ const t=Math.min(1,Math.max(0,prog-i)); m.visible=t>0; const e=1-Math.pow(1-t,3), h=m.home; m.position.set(h.x*(1+boom*.9),(h.y)*(1+boom*1.1)+(1-e)*9,h.z*(1+boom*1.2)); });
  if(tab==1){cam.zoom=1/(1+boom*.95); cam.updateProjectionMatrix();}
  frame.visible=boom<.02; const n=Math.floor(prog+1e-6), k={1:0,2:0,3:0,4:0}; order.slice(0,n).forEach(c=>k[c.size]++);
  $('#counts').innerHTML=[4,3,2,1].map(s=>`<div class="row"><i class="sw" style="background:${COL[s]}"></i><span>Side ${s}</span><span class="n">${k[s]} / 24</span></div>`).join(''); $('#pv').textContent=n+' / 96'; $('#prog').value=n; $('#play').textContent=playing?'Pause':n>=96?'Replay':'Play'; }
// ---------- scene 2: red slices
const S2=new THREE.Scene(); light(S2,16); const red=i=>[2,3,6,7].includes(i), W=11,H=5;
for(let i=0;i<10;i++){ const x=i-4.5, r=red(i);
  const p=new THREE.Mesh(new THREE.BoxGeometry(.96,.12,W),new THREE.MeshStandardMaterial({color:r?RED:'#ffffff',roughness:.8})); p.position.set(x,.06,0); p.receiveShadow=true; S2.add(p);
  const e=new THREE.LineSegments(new THREE.EdgesGeometry(new THREE.BoxGeometry(1,H,W)),new THREE.LineBasicMaterial({color:r?RED:'#a9b2b7',transparent:true,opacity:r?.85:.5})); e.position.set(x,H/2,0); S2.add(e);
  if(r){ const g=new THREE.Mesh(new THREE.BoxGeometry(.98,H,W),new THREE.MeshBasicMaterial({color:RED,transparent:true,opacity:.10,depthWrite:false})); g.position.set(x,H/2,0); S2.add(g); }
  const c=document.createElement('canvas'); c.width=c.height=128; const q=c.getContext('2d'); q.fillStyle=r?RED:'#5b6672'; q.font='700 84px Arial,sans-serif'; q.textAlign='center'; q.textBaseline='middle'; q.fillText(i+1,64,68);
  const l=new THREE.Mesh(new THREE.PlaneGeometry(1,1),new THREE.MeshBasicMaterial({map:new THREE.CanvasTexture(c),transparent:true})); l.rotation.x=-Math.PI/2; l.position.set(x,.02,W/2+.75); S2.add(l); }
function sliced(s,z){ const g=new THREE.Group(); g.s=s; for(let i=0;i<s;i++){ const m=new THREE.Mesh(new THREE.BoxGeometry(.985,s-.03,s-.03),new THREE.MeshStandardMaterial({color:COL[s],roughness:.6})); m.position.set(i+.5,s/2+.13,0); m.castShadow=true; g.add(m); } g.position.z=z; S2.add(g); return g; }
const big=sliced(4,-2.6), small=sliced(3,3.2); let pos=0, sliding=false;
function put(){ // rest on integer positions, move smoothly in between
  const cnt=g=>{ const max=10-g.s, u=pos*max, b=Math.floor(u), f=u-b, e=f<.3?0:f>.7?1:(f-.3)/.4, x=Math.min(max,b+e), at=Math.round(x); g.position.x=x-5; let n=0; g.children.forEach((m,i)=>{ const r=red(at+i); n+=r; m.material.color.set(r?RED:COL[g.s]); }); return n; };
  const a=cnt(big), b=cnt(small); $('#now').innerHTML=`Now: side 4 meets <b>${a}</b> red, side 3 meets <b>${b}</b> red.`; $('#pos').value=Math.round(pos*1000); $('#slide').textContent=sliding?'Stop':'Slide'; }
// ---------- scene 3: the list of boxes
const why={1:'A side of 4 to 7: gaps cannot be filled',2:'A side of 10: not enough red cells',3:'A side of 8: slices 3 and 6 fail'}; let step=0; const tiles=[], num=[0,0,0,0];
const rows={}; for(const b of data.boxes){ num[b.r]++; let r=rows[b.k]; if(!r){ r=rows[b.k]=document.createElement('div'); r.className='kr'; r.innerHTML=`<span>k = ${b.k}</span><div class="tiles"></div>`; $('#rows').append(r); }
  const t=document.createElement('div'); t.className='t'; t.textContent=b.b.join('×'); t.b=b; r.lastChild.append(t); tiles.push(t);
  t.onpointermove=e=>{ const T=$('#tip'); T.style.display='block'; T.textContent=`k = ${b.k}, box ${b.b.join('×')}. ${why[b.r]}.`; T.style.left=Math.min(innerWidth-T.offsetWidth-8,e.clientX+14)+'px'; T.style.top=Math.min(innerHeight-T.offsetHeight-8,e.clientY+16)+'px'; }; t.onpointerleave=()=>$('#tip').style.display='none'; }
{ const r=document.createElement('div'); r.className='kr'; r.id='winrow'; r.style.marginTop='10px'; r.innerHTML='<span>k = 24</span><div class="tiles"><div class="t win">8×12×25 works</div></div>'; $('#rows').append(r); }
const said=['All 199 possible boxes for 1 to 23 cubes of each size.','Boxes with a side of 4, 5, 6 or 7 are out.','Boxes with a side of 10 are out. Four remain.','The last four have a side of 8 and fail too. Nothing below 24 works.'];
function board(){ tiles.forEach(t=>{ t.className='t'+(t.b.r<=step?' d'+t.b.r:''); }); const cs=['','#d3deed','#cde8e2','#f8e2bb']; let left=data.boxes.length-num.slice(1,step+1).reduce((a,b)=>a+b,0);
  $('#keys').innerHTML=[1,2,3].filter(i=>i<=step).map(i=>`<div class="row"><i class="sw" style="background:${cs[i]}"></i><span>${why[i]}</span><span class="n">${num[i]}</span></div>`).join('')+`<div class="row"><i class="sw" style="background:var(--ink)"></i><span>Still possible</span><span class="n">${left}</span></div>`;
  $('#say').textContent=said[step]; $('#hint').textContent='Step '+(step+1)+' of 4'; $('#winrow').style.visibility=step==3?'visible':'hidden'; $('#next').textContent=step==3?'Start again':'Next'; }
// ---------- tabs and main loop
const view={1:[[-25,21,36],[0,3.2,0]],2:[[-8,14,24],[0,1.5,0]]};
function fit(){ const w=stage.clientWidth,h=stage.clientHeight; if(!w||!h) return; R.setPixelRatio(devicePixelRatio); R.setSize(w,h,false); cam.aspect=w/h; const wide=w>900, off=wide?Math.min(.13,170/w):0;
  cam.fov=w/h<1.2?28*Math.min(2.4,1.75/(w/h)):28; if(wide) cam.setViewOffset(w,h,-off*w,tab==1?h*.02:h*.07,w,h); else cam.setViewOffset(w,h,0,-h*.08,w,h); cam.updateProjectionMatrix(); }
function go(t){ tab=t; document.querySelectorAll('nav button').forEach(b=>b.setAttribute('aria-selected',b.dataset.t==t)); for(const i of [1,2,3]){ $('#d'+i).hidden=i!=t; if(i<3) $('#p'+i).hidden=i!=t; } $('#board').hidden=t!=3; stage.style.visibility=t==3?'hidden':'visible';
  if(t<3){ cam.position.set(...view[t][0]); ctl.target.set(...view[t][1]); cam.zoom=t==1?1/(1+boom*.95):1; fit(); ctl.update(); } if(t==2){put();} if(t==3){board(); $('#board').style.bottom=document.body.classList.contains('clean')?0:'84px';} }
document.querySelectorAll('nav button').forEach(b=>b.onclick=()=>go(+b.dataset.t));
$('#play').onclick=()=>{ if(!playing&&prog>=96) prog=0; playing=!playing; if(playing){boom=0;$('#boom').value=0;} place(); }; $('#prog').oninput=e=>{playing=false;prog=+e.target.value;place();}; $('#boom').oninput=e=>{boom=e.target.value/100;place();}; $('#spin').onchange=e=>ctl.autoRotate=e.target.checked;
$('#pos').oninput=e=>{sliding=false;pos=e.target.value/1000;put();}; $('#slide').onclick=()=>{sliding=!sliding;put();}; $('#next').onclick=()=>{step=(step+1)%4;board();};
let last=0,dir=1; function tick(n){ requestAnimationFrame(tick); const dt=Math.min(.1,(n-last)/1000); last=n; if(tab==3) return;
  if(tab==1&&playing){ prog=Math.min(96,prog+dt*$('#speed').value*1.2); if(prog>=96) playing=false; place(); }
  if(tab==2&&sliding){ pos+=dir*dt*.09; if(pos>=1){pos=1;dir=-1} if(pos<=0){pos=0;dir=1} put(); } ctl.update(); R.render(tab==1?S1:S2,cam); }
addEventListener('resize',fit); place(); go(1); requestAnimationFrame(tick);
window.demo={go,clean(v){document.body.classList.toggle('clean',v);go(tab);},set(o){ if('prog'in o)prog=o.prog; if('boom'in o)boom=o.boom; if('pos'in o)pos=o.pos; if('step'in o)step=o.step; place();put();board(); },state:()=>({tab,prog,playing,visible:M.filter(m=>m.visible).length,pos,step})};
