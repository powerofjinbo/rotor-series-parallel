"""A second rational calculation using raw-dot harmonic recurrences.

This code does not use the beta convolution formula. All matrices are
applied to finite row vectors, with no harmonic cut-off.
"""

from fractions import Fraction as Q
from math import comb
import json
from hashlib import sha256
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path


def step(d, v):
    # t P_l = (l+d-2)/(2l+d-2) P_(l+1) + l/(2l+d-2) P_(l-1)
    out = [Q(0)] * (len(v) + 1)
    for l, x in enumerate(v):
        out[l + 1] += x * Q(l + d - 2, 2 * l + d - 2)
        if l:
            out[l - 1] += x * Q(l, 2 * l + d - 2)
    return out


def size(d, l):
    return comb(d + l - 1, l) - (comb(d + l - 3, l - 2) if l >= 2 else 0)


def multiply(d, v, j, m, p):
    # v times t^p times the order-m Taylor polynomial of exp(jt).
    out = list(v)
    for k in range(m, 0, -1):
        out = [
            (v[i] if i < len(v) else 0) + x * j / k for i, x in enumerate(step(d, out))
        ]
    for _ in range(p):
        out = step(d, out)
    return out


def series(d, f, g):
    return [a * b / size(d, i) for i, (a, b) in enumerate(zip(f, g))]


def contracted(d, J, m, powers):
    main = [
        multiply(d, [Q(1)], j, m, p) for j, p in zip(J[:5], powers[:5], strict=True)
    ]
    v = series(d, main[0], main[1])
    v = multiply(d, v, J[5], m, powers[5])
    v = series(d, v, main[2])
    v = multiply(d, v, J[6], m, powers[6])
    return sum(series(d, series(d, v, main[3]), main[4]))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    spec = spec_from_file_location("pentagon", Path(__file__).with_name("pentagon.py"))
    t = module_from_spec(spec)
    spec.loader.exec_module(t)
    digests = {}
    for p, q in [(0, 0), (1, 0), (0, 1), (1, 1)]:
        v = contracted(
            t.d, t.J, 32, [p * a + q * b for a, b in zip(t.F, t.G, strict=True)]
        )
        assert type(v) == Q and v == t.count(32, p, q)
        digests[f"{p}{q}"] = sha256(str(v).encode()).hexdigest()
    print(json.dumps(dict(exact_match=True, rational_sha256=digests), sort_keys=True))
