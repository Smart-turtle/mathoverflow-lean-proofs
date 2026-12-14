$env:LEAN_SYSROOT="$(elan run leanprover/lean4:v4.34.1 lean --print-prefix)"
$env:PATH="$env:LEAN_SYSROOT/bin;$env:PATH"
$env:LEAN_PATH=(@("$PWD/verified","$PWD/mathlib/.lake/build/lib/lean") + @(Get-ChildItem mathlib/.lake/packages -Directory | ForEach-Object {"$($_.FullName)/.lake/build/lib/lean"})) -join ';'
$env:LEAN_NUM_THREADS=5

