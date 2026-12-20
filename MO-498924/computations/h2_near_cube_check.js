// Finite integer replay of the Taylor enclosure, independent of floating point.
const abs = x => x < 0n ? -x : x;
const compare = (y, n, d) => {
  const q = n ** 3n - 8n * y ** 4n * d ** 3n;
  return q < 0n ? -1 : q > 0n ? 1 : 0;
};
let A = 0, B = 0, C = 0;
for (let z = 2n; z <= 420n; z++) {
  const checkY = y => {
    if (!((z-1n)**3n < y && y < (z+1n)**3n && y !== z**3n)) throw Error("cube");
  };
  for (let a = -z/4n; a <= z/4n; a++) {
    if (a === 0n) continue;
    const y = z**3n+a;
    checkY(y);
    const d = 27n*z*z, p = (6n*z**4n + 8n*z*a)*9n*z*z;
    if (compare(y,p+8n*a*a,d)>0 || compare(y,p+24n*a*a,d)<0) throw Error("A");
    A++;
  }
  for (let k = 1n; 8n*k**3n <= z*z; k++) {
    for (const K of [k,-k]) {
      const y = z**3n+K*z;
      checkY(y);
      const d = 729n*z*z, p = (18n*z**4n+24n*K*z*z+4n*K*K)*81n*z*z;
      const s = K>0n ? -1n : 1n;
      const u = p+s*32n*k**3n, v = p+s*288n*k**3n;
      if (compare(y,u<v?u:v,d)>0 || compare(y,u<v?v:u,d)<0) throw Error("B");
      B++;
    }
    for (let a = 1n; 64n*k*a <= z; a++) {
      if (16n*k*k > z*a) continue;
      for (const K of [k,-k]) for (const J of [a,-a]) {
        const y = z**3n+K*z+J;
        checkY(y);
        const d = 288n*z, p = (18n*z**4n+24n*z*(K*z+J)+4n*K*K)*32n*z;
        const s = K*J>0n ? 1n : -1n;
        const u = p+s*144n*abs(K*J), v = p+s*297n*abs(K*J);
        if (compare(y,u<v?u:v,d)>0 || compare(y,u<v?v:u,d)<0) throw Error("C");
        C++;
      }
    }
  }
}
if (A !== 43890 || B !== 13742 || C !== 8516) throw Error("unexpected coverage");
console.log({A,B,C,total:A+B+C});
