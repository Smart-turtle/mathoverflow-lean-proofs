$env:LEAN_SYSROOT="$(elan run leanprover/lean4:v4.33.1 lean --print-prefix)"
$env:PATH="$env:LEAN_SYSROOT/bin;$env:PATH"
$env:LEAN_PATH=(@("$PWD","$PWD/mathlib/.lake/build/lib/lean") + @(Get-ChildItem $PWD/mathlib/.lake/packages -Directory | ForEach-Object {"$($_.FullName)/.lake/build/lib/lean"})) -join ';'
$env:LEAN_NUM_THREADS=5


