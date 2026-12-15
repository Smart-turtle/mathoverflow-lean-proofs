#!/usr/bin/env python3
"""Filter published von Känel–Matschke Mordell tables for x^4-2*y^6.

This replays exact arithmetic using the authors' stated table completeness,
not an independent completeness proof. No third-party data are bundled.
Source: https://bmatschke.github.io/solving-classical-diophantine-equations/#mordell-equation
Run with Python 3, Internet access, and assertions enabled (no -O).
"""
from hashlib import sha1
from math import isqrt
import re
from urllib.request import urlopen

BASE = ("https://raw.githubusercontent.com/bmatschke/"
        "solving-classical-diophantine-equations/master/mordell-equation/")
SHAS = (
    "653aef27634328c66cd605b98977e58f88cca5fc",
    "a1f959245568af434aa105bbe39eb3bd937ca12b",
    "38df62eebde7a5e3adf7357eacd7aea1ed7a2c00",
    "05f53ee04c20f914ad10a932cca198192f92c908",
    "18b0d96b283d26bdd098208171535e04bfca27bd",
)
seen, hits = set(), set()
point_count = 0
for rank, expected in enumerate(SHAS):
    name = f"allSolutions_r_{rank}_maxA_10000"
    name += "_n_300.txt" if rank else ".txt"
    with urlopen(BASE + name, timeout=30) as response:
        raw = response.read()
    assert sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() == expected
    a = None
    for line in raw.decode().splitlines():
        head = re.fullmatch(r"# a = (-?\d+):", line)
        if head:
            a = int(head[1])
            assert a not in seen and 0 < abs(a) <= 10000
            seen.add(a)
            continue
        point = re.fullmatch(r"\((-?\d+),(-?\d+)\)", line)
        if point is None:
            continue
        assert a is not None
        U, V = map(int, point.groups())
        assert V * V == U**3 + a
        point_count += 1
        V = abs(V)
        if a % 4 or U <= 0 or U % 2 or V % 2:
            continue
        y, x = isqrt(U // 2), isqrt(V // 2)
        if 2*y*y == U and 2*x*x == V:
            assert x**4 - 2*y**6 == a // 4
            hits.add((x, y, a // 4))
assert len(seen) == 20000 and point_count == 8600
assert len(hits) == 27 and max(y for x,y,a in hits) == 7
assert sorted(row for row in hits if row[1] == 7) == [(22, 7, -1042)]
assert sorted((x,y) for x,y,a in hits if abs(a) <= 64) == [(0,1),(1,1),(2,1),(3,2)]
for row in sorted(hits, key=lambda row: (row[1], row[0])):
    print(*row)
