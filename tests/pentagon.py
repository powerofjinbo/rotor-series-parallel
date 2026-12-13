"""Exact enclosure for the exponential O(5) chorded pentagon in the paper."""

import json
import importlib.util
from fractions import Fraction as Q
from math import factorial, ceil
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "exact", Path(__file__).with_name("exact.py")
)
ex = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ex)

J = tuple(map(Q, ["1", "3/2", "2", "1/2", "5/4", "7/4", "2"]))
F = (2, 0, 1, 0, 1, 0, 0)
G = (0, 1, 0, 3, 0, 0, 0)
d = 5


def count(m, p, q):
    coeff = []
    for x, f, g in zip(J, F, G, strict=True):
        w = (Q(0),) * (p * f + q * g) + tuple(x**r / factorial(r) for r in range(m + 1))
        coeff.append(ex.at_u(w))
    v = ex.times(ex.star(d, coeff[0], coeff[1]), coeff[5])
    v = ex.times(ex.star(d, v, coeff[2]), coeff[6])
    v = ex.star(d, v, coeff[3])
    h = sum(ex.star(d, v, coeff[4]))
    assert type(h) == Q and h > 0
    return h


def enclose(m):
    # exp(sum J) < 3^ceil(sum J). The omitted coefficients after
    # integration are nonnegative by the component expansion.
    error = 3 ** ceil(sum(J)) * sum(x ** (m + 1) / factorial(m + 1) for x in J)
    z, f, g, h = (count(m, p, q) for p, q in [(0, 0), (1, 0), (0, 1), (1, 1)])
    low = h / (z + error) - (f + error) * (g + error) / z**2
    high = (h + error) / z - f * g / (z + error) ** 2
    assert 0 < low < high < 1
    return error, low, high


def decimal(x, places, up=False):
    t = x * 10**places
    n = ceil(t) if up else t.numerator // t.denominator
    return "0." + str(n).zfill(places)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    err, lo, hi = enclose(32)
    assert hi - lo < Q(1, 10**19)
    print(
        json.dumps(
            dict(
                d=d,
                degree=32,
                J=list(map(str, J)),
                F=F,
                G=G,
                unnormalized_error=str(err),
                covariance_lower=decimal(lo, 20),
                covariance_upper=decimal(hi, 20, True),
            ),
            sort_keys=True,
        )
    )
