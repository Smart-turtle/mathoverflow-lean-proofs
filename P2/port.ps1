param($name="FourExponentials")
. ./old.ps1
$ns="OAI.NumberTheory.Transcendence"
if ($name -eq "FourExponentials") { $ns+=".Exponential";$t="$ns.four_exponentials_conjecture" } else { $ns+=".MixedTate";$t="$ns.Hoffman.algebraicIndependent_pi_oddZeta" }
$dir=""+$ns.Replace('.','/')
New-Item -ItemType Directory -Force $dir | Out-Null
& ./.lake/build/bin/verify.exe "../P1/$name.ndjson" "$ns.$name" $t "$dir/$name.olean" *> "$name.log"



