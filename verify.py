#!/usr/bin/env python3
"""Zero-dependency verifier for Rotgé & Tenenbaum (arXiv:2602.02349) k=3 and k=4 record counterexamples."""

import math


def all_divisors(n: int) -> list[int]:
    divs = [1]
    t = n
    p = 2
    while p * p <= t:
        if t % p == 0:
            c = 0
            while t % p == 0:
                t //= p
                c += 1
            cur = list(divs)
            pk = 1
            for _ in range(c):
                pk *= p
                divs.extend(x * pk for x in cur)
        p += 1
    if t > 1:
        divs.extend(x * t for x in list(divs))
    return sorted(divs)


def main() -> None:
    # k = 3 record
    n3 = 278_129_550_930
    assert n3 == 2 * 3 * 5 * 7 * (11**2) * 29 * 37 * (101**2)
    ds3 = all_divisors(n3)
    assert len(ds3) == 576
    best3 = None
    mins3 = []
    boxes3 = 0
    for i, a in enumerate(ds3):
        if a**3 > n3:
            break
        r = n3 // a
        for j in range(i, len(ds3)):
            b = ds3[j]
            if b * b > r:
                break
            if r % b != 0:
                continue
            c = r // b
            boxes3 += 1
            s = a * b + a * c + b * c
            if best3 is None or s < best3:
                best3 = s
                mins3 = [(a, b, c)]
            elif s == best3:
                mins3.append((a, b, c))
    assert best3 == 128_799_341
    assert mins3 == [(5555, 6699, 7474), (5858, 6105, 7777)]
    print(f"[PASS] k=3: N3={n3}, {len(ds3)} divisors, {boxes3} boxes, HS3={best3}, mins={mins3}")

    # k = 4 record
    n4 = 1_813_682_801_614_530
    assert n4 == 6521 * n3
    ds4 = all_divisors(n4)
    assert len(ds4) == 1152
    best4 = None
    mins4 = []
    boxes4 = 0
    for i, w in enumerate(ds4):
        if w**4 > n4:
            break
        r1 = n4 // w
        for j in range(i, len(ds4)):
            x = ds4[j]
            if x**3 > r1:
                break
            if r1 % x != 0:
                continue
            r2 = r1 // x
            for l in range(j, len(ds4)):
                y = ds4[l]
                if y * y > r2:
                    break
                if r2 % y != 0:
                    continue
                z = r2 // y
                boxes4 += 1
                s = w * x * y + w * x * z + w * y * z + x * y * z
                if best4 is None or s < best4:
                    best4 = s
                    mins4 = [(w, x, y, z)]
                elif s == best4:
                    mins4.append((w, x, y, z))
    assert best4 == 1_118_030_053_591
    assert mins4 == [(5555, 6521, 6699, 7474), (5858, 6105, 6521, 7777)]
    print(f"[PASS] k=4: N4={n4}, {len(ds4)} divisors, {boxes4} boxes, HS4={best4}, mins={mins4}")


if __name__ == "__main__":
    main()
