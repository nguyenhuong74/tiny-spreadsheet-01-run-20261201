import{mkdirSync as m,readdirSync as d,readFileSync as r,writeFileSync as w}from'node:fs';
const[eV,eN,eD,eA,eR,eQ,eC]='#VALUE! #NUM! #DIV/0! #N/A #REF! #NAME? #CIRC!'.split(' ').map(e=>({e})),io=v=>v&&typeof v=='object',iE=v=>io(v)&&v.e,iR=v=>io(v)&&v.r,bd=v=>iE(v)?v:iR(v)?eV:null,
[tn,ts,tb]=['number','string','boolean'].map(t=>v=>typeof v==t),M=Math,isA=Array.isArray,RE=/^[+-]?(\d+(\.\d+)?|\.\d+)([eE][+-]?\d+)?%?$/,cd=s=>s.charCodeAt(0)-64,
N=v=>iE(v)?v:iR(v)?eV:tn(v)?v:tb(v)?v?1:0:v==null?0:RE.test(v.trim())?parseFloat(v)/(v.trim().endsWith('%')?100:1):eV,
T=v=>v==null?'':tb(v)?v?'TRUE':'FALSE':tn(v)?String(Number(v.toPrecision(15))):v,
B=v=>bd(v)||(tb(v)?v:tn(v)?v!=0:v==null?false:(t=>t=='TRUE'?true:t=='FALSE'?false:eV)(v.toUpperCase())),
J=v=>iE(N(v))?N(v):M.trunc(N(v)),rk=v=>tn(v)?0:ts(v)?1:2,
FN='SUM AVERAGE MIN MAX COUNT CONCAT IF VLOOKUP INDEX MATCH LEFT RIGHT LEN DATE YEAR MONTH DAY'.split(' '),MN='11111123221113111',MX='99999934332213111',OP='<= >= <> = < > & + - * / ^'.split(' ');
function C(a,b){if(a==null&&b==null)return 0;
if(a==null)a=tn(b)?0:ts(b)?'':false;if(b==null)b=tn(a)?0:ts(a)?'':false;
const q=rk(a)-rk(b);if(q)return q<0?-1:1;
if(ts(a)){a=a.toLowerCase();b=b.toLowerCase()}if(tb(a)){a=a?1:0;b=b?1:0}
return a<b?-1:a>b?1:0}
function P(s){let p=0;const k=()=>{while(s[p]==' ')p++},
pr=()=>{k();const c=s[p];
if(c=='('){p++;const x=ex(1);k();p++;return x}
const m=s.slice(p).match(/^(?:"((?:[^"]|"")*)"|(\d+(?:\.\d+)?|\.\d+)|(\$?[A-Za-z][\w.]*(\$\d+)?))/);
if(!m){p++;return['x']}p+=m[0].length;
if(m[1]!=null)return['s',m[1].replace(/""/g,'"')];
if(m[2])return['n',parseFloat(m[2])];
const w=m[3];k();
if(s[p]=='('){p++;const a=[];k();if(s[p]!=')')for(;;){a.push(ex(1));k();if(s[p]!=',')break;p++}p++;return['c',w.replace(/\$/g,'').toUpperCase(),a]}
const q=w.match(/^\$?([A-Z])\$?(\d+)$/);
if(q){const c1=cd(q[1]),r1=+q[2];k();
if(s[p]==':'){p++;const n2=pr();if(n2[0]!='r')return['x'];
return['g',M.min(c1,n2[1]),M.min(r1,n2[2]),M.max(c1,n2[1]),M.max(r1,n2[2])]}
return['r',c1,r1]}
return w=='TRUE'?['b',true]:w=='FALSE'?['b',false]:['x']},
un=()=>{k();let x=s[p]=='-'||s[p]=='+'?['u',s[p++]=='-'?0:1,un()]:pr();
for(;;){k();if(s[p]!='%')return x;p++;x=['u',2,x]}},
ex=mp=>{let l=un();for(;;){k();const m=s.slice(p).match(/^(<=|>=|<>|[=<>+\-*/^&])/);if(!m)return l;
const o=OP.indexOf(m[0]),q=o<6?1:o==6?2:o<9?3:o<11?4:5;
if(q<mp)return l;p+=m[0].length;l=['o',o,l,ex(q+1)]}};
return ex(1)}
function R(cs){const fm=[...cs].filter(([,v])=>isA(v)),cc={},mm={},ed={},rn=(c,r)=>String.fromCharCode(64+c)+r;
function cl(n,o){if(n[0]=='r'){const k=rn(n[1],n[2]);if(isA(cs.get(k)))o.push(k)}
else if(n[0]=='g')for(const[k]of fm){const c=cd(k),r=+k.slice(1);if(c>=n[1]&&c<=n[3]&&r>=n[2]&&r<=n[4])o.push(k)}
else if(n[0]=='c')n[2].forEach(a=>cl(a,o));
else if(n[0]=='u')cl(n[2],o);else if(n[0]=='o'){cl(n[2],o);cl(n[3],o)}}
for(const[k,a]of fm){const o=[];cl(a,o);ed[k]=o}
for(const[k]of fm){const seen=[],s=[...ed[k]];
while(s.length){const x=s.pop();if(x==k){cc[k]=1;break}
if(!seen.includes(x)){seen.push(x);s.push(...ed[x])}}}
function y(c,r){const k=rn(c,r);if(cc[k])return eC;
const v=cs.get(k);if(!isA(v))return v??null;
return k in mm?mm[k]:mm[k]=g(v)}
const iF=n=>n[0]=='r'||n[0]=='g',dm=n=>n[0]=='r'?[n[1],n[2],1,1]:[n[1],n[2],n[3]-n[1]+1,n[4]-n[2]+1],
rv=n=>{const[c,r,w,h]=dm(n),o=[];for(let i=0;i<h;i++)for(let j=0;j<w;j++)o.push(y(c+j,r+i));return o},
av=A=>A.flatMap(a=>iF(a)?rv(a).map(v=>[v,1]):[[g(a),0]]),eJ=a=>J(g(a));
function lk(val,list,ty){let best=-1;for(let i=0;i<list.length;i++){const v=list[i];
if(v==null||iE(v)||typeof v!=typeof val)continue;const c=C(v,val);
if(ty?ty*c>0:c==0)return ty?best:i;if(ty)best=i}return best}
function g(n){const t=n[0];
if('nsb'.includes(t))return n[1];if(t=='x')return eQ;
if(t=='r')return y(n[1],n[2]);if(t=='g')return{r:1};
if(t=='u'){const v=g(n[2]);if(n[1]==1)return bd(v)||v;
const x=N(v);return iE(x)?x:n[1]==2?x/100:x==0?0:-x}
if(t=='o'){const op=n[1],l=g(n[2]);
if(op<7){const b=bd(l);if(b)return b;const r=g(n[3]),b2=bd(r);
if(b2)return b2;const c=C(l,r);return op==6?T(l)+T(r):[c<=0,c>=0,c!=0,c==0,c<0,c>0][op]}
const a=N(l);if(iE(a))return a;const b=N(g(n[3]));if(iE(b))return b;
const x=op<10?op==7?a+b:op==8?a-b:a*b:op==10?b==0?eD:a/b:a==0?b==0?eN:b<0?eD:M.pow(a,b):M.pow(a,b);
return iE(x)?x:isFinite(x)?x:eN}
return f(n[1],n[2])}
function f(name,A){const i=FN.indexOf(name);if(i<0)return eQ;
if(A.length<+MN[i]||A.length>(MX[i]==9?99:+MX[i]))return eV;
const[a0,a1,a2,a3]=A;
if(i<6){let sum=0,cnt=0,mn=1/0,mx=-1/0,o='';
const take=x=>{sum+=x;mn=mn<x?mn:x;mx=mx>x?mx:x;cnt++};
for(const[v,rf]of av(A)){
if(i<4){if(rf&&iE(v))return v;const x=rf?v:N(v);if(iE(x))return x;if(!rf||tn(v))take(x)}
else if(i==4){if(tn(v)||!rf&&(tb(v)||ts(v)&&RE.test(v.trim())))cnt++}
else{const b=iE(v)?v:!rf&&iR(v)?eV:null;if(b)return b;o+=T(v)}}
return i==0?isFinite(sum)?sum:eN:i==1?cnt?isFinite(sum/cnt)?sum/cnt:eN:eD:i<4?cnt?i==2?mn:mx:0:i==4?cnt:o}
if(i==6){const c=B(g(a0));return iE(c)?c:c?g(a1):a2?g(a2):false}
if(i==7||i==9){const val=g(a0),b=bd(val);
if(b||val==null||!iF(a1))return b||(val==null?eA:eV);
const[c,r,w,h]=dm(a1);
if(i==7){const col=eJ(a2);if(iE(col))return col;
const ap=a3?B(g(a3)):true;if(iE(ap))return ap;
if(col<1)return eV;if(col>w)return eR;
const j=lk(val,rv(a1).filter((_,t)=>t%w==0),ap?1:0);
return j<0?eA:y(c+col-1,r+j)}
const ty=a2?eJ(a2):1;if(iE(ty))return ty;
if(h>1&&w>1)return eA;const j=lk(val,rv(a1),M.sign(ty));
return j<0?eA:j+1}
if(i==8){if(!iF(a0))return eV;const[c,r,w,h]=dm(a0);let row,col;
if(A.length==2){const x=eJ(a1);if(iE(x))return x;
if(h==1&&w>1){row=1;col=x}else{row=x;col=1}}
else{row=eJ(a1);if(iE(row))return row;col=eJ(a2);if(iE(col))return col}
return row<1||col<1?eV:row>h||col>w?eR:y(c+col-1,r+row-1)}
if(i<13){const v=g(a0),b=bd(v);if(b)return b;const s=T(v);
if(i==12)return s.length;const n=a1?eJ(a1):1;
return iE(n)?n:n<0?eV:i==10?s.slice(0,n):n==0?'':s.slice(-n)}
if(i==13){const a=A.map(eJ),b=a.find(iE);if(b)return b;
const ser=a[0]<1900||a[0]>9999?0:Date.UTC(a[0],a[1]-1,a[2])/864e5+25569;
return ser>=61&&ser<=2958465?ser:eN}
const v=N(g(a0));if(iE(v))return v;const s=M.floor(v);
if(s<61||s>2958465)return eN;const dt=new Date((s-25569)*864e5);
return[dt.getUTCFullYear(),dt.getUTCMonth()+1,dt.getUTCDate()][i-14]}
const fmt=v=>v==null?'0':iE(v)?v.e:iR(v)?eV.e:tb(v)?v?'TRUE':'FALSE':
tn(v)?isFinite(v)?String(v==0?0:v):eN.e:JSON.stringify(v);
return fm.map(([k])=>k+'\t'+fmt(y(cd(k),+k.slice(1)))+'\n').join('')}
const{MAKEFUN_INPUT_DIR:I='/input',MAKEFUN_OUTPUT_DIR:O='/output'}=process.env;
for(const id of d(I)){const cs=new Map();
for(const line of r(`${I}/${id}/workbook.txt`,'utf8').split('\n')){if(!line)continue;
const t=line.indexOf('\t'),ref=line.slice(0,t),ct=line.slice(t+1);
cs.set(ref,ct[0]=='='?P(ct.slice(1)):ct[0]=="'"?ct.slice(1):ct=='TRUE'?true:
ct=='FALSE'?false:/^-?\d+(\.\d+)?$/.test(ct)?parseFloat(ct):ct)}
m(`${O}/${id}`,{recursive:true});w(`${O}/${id}/values.txt`,R(cs))}
