param($name)
. ./env.ps1
$env:LEAN_PATH=$env:LEAN_PATH.Replace("/compiled","/verified")
Push-Location verified
lean -j4 --trust=0 -DmaxHeartbeats=800000 -o "$name.olean" "$name.lean" *> "$name.log"
Pop-Location


