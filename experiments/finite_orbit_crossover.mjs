// Symbolic orbit-template enumeration certificate. Not a total bit-cost theorem.
// Mazor and Pass, ECCC TR26-347, and GIR's finite retrieval blueprint.
import {pathToFileURL} from "node:url";
import {retrieval} from "./finite_symbolic_crossover.mjs";
import {selfTestOrbit} from "./finite_orbit_allocation.mjs";
function ceilDiv(a,b){return (a+b-1n)/b;}

function ceilLog(x){if(x<1n)throw Error("positive integer");return x===1n?0:(x-1n).toString(2).length;}

function log2(x){let s=Math.max(0,x.toString(2).length-53);return Math.log2(Number(x>>BigInt(s)))+s;}

function ratio(a,b){return a===0n?0:2**(log2(a)-log2(b));}

function orbitCertificate(p,g,q,{extraBits=0,extraDegree=0}={}){
  if(!Number.isSafeInteger(g)||g<2||g>1024||!Number.isSafeInteger(q)||q<2||q>65536||!Number.isSafeInteger(extraBits)||extraBits<0||!Number.isSafeInteger(extraDegree)||extraDegree<0)throw Error("invalid parameters");
  const {k,t,r,L,B,h}=p,u=2*k,G=BigInt(g),Q=BigInt(q),J=BigInt(k);
  const den=(Q-1n)*L*J*G,num=6n*Q*B*J*G+3n*BigInt(h)*(Q-1n)*L*G+(Q-1n)*L*J;
  const base={k,t,r,g,q,rateUpper:ratio(num,den),extraBits,extraDegree};
  if(num>=den)return {...base,status:"rate-not-certified-below-one"};
  const K=G**BigInt(u),W=(G*(G+1n)/2n)**BigInt(u),m=2n*Q*Q*BigInt(u+1)**2n,M=m*W,D=(K&(K-1n))===0n?6n:9n;
  const C=ceilDiv(Q*(3n*K+D*K*K),Q-1n)+M*L;
  const O=ceilDiv(2n*B*C,L)+1n+BigInt(ceilLog(BigInt(u)*G)),margin=den-num;
  const holds=e=>margin*(1n<<BigInt(e))>den*(O+BigInt(e+3)+BigInt(extraBits)+BigInt(extraDegree)*BigInt(e+2));
  let e=Math.max(1,O.toString(2).length);
  while(!holds(e))e++;
  while(e>1&&holds(e-1))e--;
  return {...base,status:"certified-enumeration-envelope",log2TemplateCap:log2(M),log2Padding:log2(C),log2AddressSpace:log2(K),log2BlockCapacity:log2(L),dyadicThresholdExponent:e,log10SufficientInput:e*Math.LOG10E*Math.LN2,marginLower:ratio(margin,den)};
}
const grid=[[4096,261],[5120,295],[6144,326],[7168,356],[8192,383],[9216,408],[10240,433],[11264,456],[12288,479],[13312,500],[14336,521],[15360,541],[16384,561],[20480,634],[24576,700],[32768,819],[7086,353],[7087,353],[6761,345],[7090,352],[6762,345],[7091,352],[6763,345],[7092,354]];
function orbitSweep(retrieval){
  const out=[];
  for(const [k,t] of grid){const p=retrieval(k,t);
    for(let q=2;q<=4096;q*=2)for(let g=2;g<=64;g++){
      const c=orbitCertificate(p,g,q);
      if(c.status==="certified-enumeration-envelope"){out.push(c);break;}
    }
  }
  return out.sort((a,b)=>a.dyadicThresholdExponent-b.dyadicThresholdExponent);
}

function selfTestOrbitCertificate(retrieval){
 const p=retrieval(7086,353),c=orbitCertificate(p,8,1024);
 if(c.status!=="certified-enumeration-envelope"||c.dyadicThresholdExponent!==87492)throw Error("independent Python threshold mismatch");
 const p2=retrieval(7168,356),c2=orbitCertificate(p2,8,8);
 if(c2.dyadicThresholdExponent!==88483)throw Error("second threshold mismatch");
 if(orbitCertificate(p,8,8).status!=="rate-not-certified-below-one")throw Error("nonfeasible rate");
 return "passed three independent exact-arithmetic threshold fixtures";
}
export {orbitCertificate,orbitSweep,selfTestOrbitCertificate};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const args=process.argv.slice(2);
 if(args[0]==="--test"){console.log(selfTestOrbit());console.log(selfTestOrbitCertificate(retrieval));}
 else if(args[0]==="--sweep")console.log(JSON.stringify(orbitSweep(retrieval),null,2));
 else{const [k,t,g,q,c=0,d=0]=args.map(Number);console.log(JSON.stringify(orbitCertificate(retrieval(k,t),g,q,{extraBits:c,extraDegree:d}),null,2));}
}
