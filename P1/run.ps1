$ErrorActionPreference="Stop"
Set-Location $PSScriptRoot
if ((git -C mathlib rev-parse HEAD) -ne "d13f23b723b8a846827a245b89c10fc7d3f11612"){throw "wrong Mathlib"}
if (!(Test-Path mathlib/.lake/build/lib/lean/Mathlib.olean)){throw "run lake exe cache get in mathlib first"}
Push-Location replay
lake build verify
if ($LASTEXITCODE){throw "build failure"}
Pop-Location
if (!(Test-Path FourExponentials.zst) -or !(Test-Path HoffmanBasis.zst)){python mit.py}
python expand.py > localhash.txt
if ($LASTEXITCODE -or (Compare-Object (Get-Content hashes.txt) (Get-Content localhash.txt))){throw "certificate mismatch"}
foreach ($pair in @("FourExponentials Mo361461","HoffmanBasis LogSine510844")){
  $name,$proof=$pair.Split(" ")
  ./verify.ps1 $name
  if ($LASTEXITCODE -or !(Select-String -Quiet "Replayed " "$name.clean.log") -or (Select-String -Quiet "PANIC" "$name.clean.log")){throw "replay failure"}
  ./final.ps1 $proof
  $log="verified/$proof.log"
  if ($LASTEXITCODE -or !(Select-String -Quiet "checkOriginal.*depends on axioms: \[propext, Classical.choice, Quot.sound\]" $log) -or (Select-String -Quiet "sorry|PANIC|error:" $log)){throw "proof failure"}
}
