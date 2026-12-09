// Symbolic single-level retrieval crossover, not a total bit-cost theorem.
import {pathToFileURL} from "node:url";
import {retrieval} from "./finite_symbolic_crossover.mjs";
import {orbitCertificate} from "./finite_orbit_crossover.mjs";
import {parameters, selfTestSingleLevel} from "./finite_single_level_retrieval.mjs";

function certificate(k,t,g,q,overhead={}){
 const p=retrieval(k,t);
 const s=parameters(k,p.r);
 return {...orbitCertificate({...p,B:s.B},g,q,overhead),packetWidth:s.width,oldPacketWidth:2*k+1};
}
const grid=[[5555,267,7],[5229,258,8],[5556,266,7],[5230,258,8],[5560,266,7],[5240,258,8],[5000,250,9]];
function sweep(){
 const results=[];
 for(const [k,t,g] of grid)for(const q of [32,64,128,256,1024]){
  const c=certificate(k,t,g,q);
  if(c.status==="certified-enumeration-envelope")results.push(c);
 }
 return results.sort((a,b)=>a.dyadicThresholdExponent-b.dyadicThresholdExponent);
}
function selfTest(){
 const c=certificate(5555,267,7,256);
 if(c.status!=="certified-enumeration-envelope"||c.dyadicThresholdExponent!==64566||c.packetWidth!==1563)throw Error("independent threshold mismatch");
 const d=certificate(5560,266,7,64);
 if(d.dyadicThresholdExponent!==64618)throw Error("second threshold mismatch");
 return "passed two independent exact-integer threshold fixtures";
}
export {certificate,sweep,selfTest};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const args=process.argv.slice(2);
 if(args[0]==="--test"){console.log(selfTestSingleLevel());console.log(selfTest());}
 else if(args[0]==="--sweep")console.log(JSON.stringify(sweep(),null,2));
 else{const [k,t,g,q,c=0,d=0]=args.map(Number);console.log(JSON.stringify(certificate(k,t,g,q,{extraBits:c,extraDegree:d}),null,2));}
}
