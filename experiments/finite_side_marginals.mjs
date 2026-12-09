// Side-specific disjointness measurements in the first-owner zero-cutoff quotient.
// Exact occupied-variable coefficient verification; optional integer scaling.
import {pathToFileURL} from "node:url";
function choose(n,j){if(j<0||j>n)return 0n;j=Math.min(j,n-j);let z=1n;for(let i=1;i<=j;i++)z=z*BigInt(n-i+1)/BigInt(i);return z;}

function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}

function pc(x){let n=0;while(x){x&=x-1n;n++;}return n;}

function* subsets(bits,r,start=0,x=0n){if(!r){yield x;return;}for(let i=start;i<=bits.length-r;i++)yield* subsets(bits,r-1,i+1,x|bits[i]);}

function sideMeasurements(p,b,axis,{single=false,reduced=false,maxCells=200000,maxWeight=4096,maxBits=128}={}){
 if(b.left[axis]===b.right[axis])return {status:"excluded",reason:"coincident labels"};
 if(!Number.isSafeInteger(p.k)||p.k<1||p.u!==2*p.k||p.r<0||p.r>=p.k||axis<0||axis>=p.u)throw Error("parameters");
 const bit=1n<<BigInt(axis),bits=Array.from({length:p.u},(_,a)=>1n<<BigInt(a)).filter(x=>x!==bit),forms=[],rows=new Map(),scales=new Map();
 let cells=0;
 for(let s=0;s<2;s++){
  const ts=b.slots.filter(t=>Number(!!(t.S&bit))===s);
  if(!ts.length)continue;
  const c=p.k-1+s,div=Array.from({length:p.r+1},(_,j)=>choose(c-j,p.r-j));
  const D=single?div.reduce((a,b)=>a/gcd(a,b)*b,1n):1n;
  if(D.toString(2).length>maxBits)return {status:"excluded",reason:"scale bits"};
  const levels=single?[p.r]:Array.from({length:p.r+1},(_,i)=>i);
  const count=levels.reduce((z,j)=>z+choose(p.u-1,j),0n);
  if(count*BigInt(ts.length)>BigInt(maxCells-cells))return {status:"excluded",reason:"measurement cells"};
  cells+=Number(count)*ts.length;
  // At r=1, sum of all singleton disjointness hints is c times
  // the total hint. Omit one coordinate without dividing.
  let omit=0n;
  if(reduced&&!single&&p.r===1){
   let best=-1;
   for(const V of bits){const w=ts.filter(t=>!(V&t.S)).length;if(w>best){best=w;omit=V;}}
  }
  const local=[];
  for(const j of levels)for(const V of subsets(bits,j)){
   if(V===omit&&omit!==0n)continue;
   const weights=new Map();
   for(const t of ts)if(!(V&t.S))weights.set(t.v,(weights.get(t.v)||0)+1);
   if(!weights.size)continue;
   if([...weights.values()].reduce((a,b)=>a+b,0)>maxWeight)return {status:"excluded",reason:"measurement weight"};
   const index=forms.length;forms.push(weights);local.push({V,index});
  }
  for(const t of ts){
   const S=t.S&~bit,row=new Map();
   for(const {V,index} of local){
    let a=0n;
    if(single){const m=pc(S&V);for(let j=0;j<=m;j++)a+=(j%2?-1n:1n)*choose(m,j)*(D/div[j]);}
    else if(omit!==0n&&(S&omit))a=V===0n?1n-BigInt(c):(V&S)?0n:1n;
    else if((V&S)===V)a=pc(V)%2?-1n:1n;
    if(a){if((a<0n?-a:a).toString(2).length>maxBits)return {status:"excluded",reason:"decoder bits"};row.set(index,a);}
   }
   // Independent occupied-variable coefficient check using original alternating prefix.
   const want=new Map(),got=new Map();
   for(const z of ts){
    let h=0n;for(let U=S;;U=(U-1n)&S){if(pc(U)<=p.r&&!(U&z.S))h+=pc(U)%2?-1n:1n;if(!U)break;}
    want.set(z.v,(want.get(z.v)||0n)+D*h);
   }
   for(const [i,a] of row)for(const [v,w] of forms[i])got.set(v,(got.get(v)||0n)+a*BigInt(w));
   if([...new Set([...want.keys(),...got.keys()])].some(v=>(want.get(v)||0n)!==(got.get(v)||0n)))throw Error("structured reconstruction");
   rows.set(t.id,row);scales.set(t.id,D);
  }
 }
 return {status:"factored",forms,rows,scales,cells};
}

function test(){
 let cases=0,rows=0,scaled=0;
 for(let k=1;k<=4;k++)for(let r=0;r<k;r++){
  const u=2*k,ss=[...subsets(Array.from({length:u},(_,i)=>1n<<BigInt(i)),k)];
  for(let axis=0;axis<u;axis++)for(let variant=0;variant<3;variant++){
   const b={left:Array(u).fill(0),right:Array(u).fill(1),slots:ss.filter((_,i)=>variant!==1||i%3!==0).map((S,i)=>({S,v:variant===2?i%3:i,id:i}))};
   for(const [single,reduced] of [[false,false],[true,false],...(r===1?[[false,true]]:[])]){
    const f=sideMeasurements({k,r,u},b,axis,{single,reduced});
    if(f.status!=="factored")throw Error("test refusal");
    cases++;rows+=f.rows.size;scaled+=[...f.scales.values()].filter(x=>x>1n).length;
   }
  }
 }
 return {cases,rows,scaled};
}
export {sideMeasurements,test};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href)console.log(test());
