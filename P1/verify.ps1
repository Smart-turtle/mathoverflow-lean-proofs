param($name="FourExponentials")
. ./env.ps1
$ns="OAI.NumberTheory.Transcendence"
if ($name -eq "FourExponentials") { $ns+=".Exponential";$t="$ns.four_exponentials_conjecture" } else { $ns+=".MixedTate";$t="$ns.Hoffman.algebraicIndependent_pi_oddZeta" }
$dir="verified/"+$ns.Replace('.','/')
New-Item -ItemType Directory -Force $dir | Out-Null
& ./replay/.lake/build/bin/verify.exe "$name.ndjson" "$ns.$name" $t "$dir/$name.olean" *> "$name.clean.log"

