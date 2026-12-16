// Node.js 18+: node pell_local_screen.js
// Modular replay for D=2 and the norm-one unit 3+2√2.
// Does not construct the exponentially long coordinates or test actual powers.
"use strict";
const D = 2n;
const gcd = (a,b) => b ? gcd(b,a%b) : a;
const lcm = (a,b) => a/gcd(a,b)*b;
const mul = ([a,b],[c,d],m) => [(a*c+D*b*d)%m,(a*d+b*c)%m];
function unitPow(k,m) {
  let out=[1n,0n], u=[3n,2n];
  for (; k; k >>= 1n) {
    if (k & 1n) out=mul(out,u,m);
    u=mul(u,u,m);
  }
  return out;
}
function primes(L) {
  return Array.from({length:L-1},(_,i)=>i+2).filter(p=>{
    for(let d=2;d*d<=p;d++) if(p%d===0)return false;
    return true;
  });
}
function check(L) {
  const s=BigInt(L);
  let x=1n,j=0n;
  while(2n*x<=s){x*=2n;j++;}
  const mod2=1n<<(2n*j+3n);
  const odd=primes(L).filter(p=>p>2).map(BigInt);
  let period=lcm(mod2,216n);
  for(const p of odd) period=lcm(period,p*p-1n);
  const minK=1n<<s, k=period*((minK+period-1n)/period);
  const mods=[mod2,27n,...odd], norm=x**4n-D;
  for(const m of mods) {
    const [a,b]=unitPow(k,m);
    const [A,B]=mul([a,b],[x*x,1n],m);
    if (a!==1n || b!==0n || A!==x*x%m || B!==1n ||
        ((A*A-D*B*B-norm)%m)!==0n)
      throw new Error("Failed modulo "+m);
  }
  return {L,oddPrimes:odd.length,x:x.toString(),norm:norm.toString(),
          exponentBits:k.toString(2).length,moduliChecked:mods.length};
}
for(const L of [20,40,80,160,320]) console.log(JSON.stringify(check(L)));
