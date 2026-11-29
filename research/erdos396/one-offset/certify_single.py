"""Exact rational checks of the one-offset survival margin."""
from fractions import Fraction as F


def log_ratio(j):
    """Enclose log(1+1/j) using 2 atanh(1/(2j+1))."""
    return log_bounds(1+F(1,j))


def log_bounds(x):
    """Enclose log(x) on 1 ≤ x ≤ 2 by its positive atanh series."""
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    lower = sum(2 * z**(2*r+1) / (2*r+1) for r in range(8))
    upper = lower + 2 * z**17 / (17 * (1-z*z))
    return lower, upper


levels = 20
first_moment = sum(F(1,2**(j-1)) * log_ratio(j)[1] for j in range(1, levels+1))
# For j > levels, log(1+1/j) ≤ 1/(levels+1).
first_moment += F(1,2**(levels-1)*(levels+1))
pair_saving = log_ratio(2)[0]**2 / 8
margin = 1 - first_moment + pair_saving
assert first_moment < F(1015668,1000000)
assert pair_saving > F(20550,1000000)
assert margin > F(4882,1000000) > F(1,205)
print("Rational bounds: first moment < 1.015668, pair saving > 0.020550.")
print("The lower density is > 0.004882 > 1/205.")

# Each rectangle uses beta from 1/2 up to 1 minus the RIGHT alpha
# endpoint. Thus every accepted prime pair has exponents adding to ≤ 1.
mixed = F(0)
bins = 32
for j in range(2,6):
    left, right = F(1,j+1), F(1,j)
    width = (right-left)/bins
    for r in range(bins):
        a, b = left+r*width, left+(r+1)*width
        mixed += F(1,2**(j-1)) * log_bounds(b/a)[0] * log_bounds(2*(1-b))[0]

strong_margin = margin+mixed
smooth_upper = 1-log_ratio(1)[0]
assert smooth_upper < F(307,1000)
assert strong_margin > F(79,1000)
assert 4*strong_margin > smooth_upper
print("Including the certified mixed rectangles: lower density > 0.079.")
print("Upper smooth density < 0.307, so four times the lower bound exceeds it.")
