"""Certified additional overlap for one-offset smooth progressions."""
from fractions import Fraction as F

from certify_single import log_bounds, margin, smooth_upper


def down(x):
    """Keep the rational lower endpoint short after each positive integral."""
    den = 10**12
    return F((x*den).__floor__(),den)


bins = 256
giant_medium = F(0)
smooth_pairs = F(0)
for j in range(2,16):
    left, right = F(1,j+1), F(1,j)
    width = (right-left)/bins
    single_mark = F(1,2**(j-1))
    for r in range(bins):
        a, b = left+r*width, left+(r+1)*width
        log_cell = log_bounds(b/a)[0]
        giant_medium += down(single_mark * log_cell * log_bounds(2*(1-b))[0])
        if j >= 3:
            for threshold in (F(1,2), F(2,3)):
                beta_floor = max(F(1,3),threshold-a)
                if beta_floor < F(1,2):
                    # Half edge credit times failure probability 1/2 at the upper prime.
                    smooth_pairs += down(single_mark * F(1,4) * log_cell
                                         * log_bounds(F(1,2)/beta_floor)[0])

lower = margin + giant_medium + smooth_pairs
assert giant_medium > F(800,10000)
assert smooth_pairs > F(180,10000)
assert lower > F(1029,10000)
assert 3*lower > smooth_upper
print("All-prime digit passing lower density > 0.1029.")
print("Three times the lower bound exceeds the smooth upper density.")

# Interior failures on smooth endpoints at the fixed cutoff C=100.
mu_lo = mu_hi = nonsmooth_pairs_hi = F(0)
for j in range(2,6):
    left, right = F(1,j+1),min(F(1,j),F(49,100))
    w = F(1,2**(j-1))
    lo, hi = log_bounds(right/left)
    mu_lo += w*lo
    mu_hi += w*hi
    width = (right-left)/bins
    for r in range(bins):
        a, b = left+r*width, left+(r+1)*width
        # Upper rectangle for the companion q uses the LEFT alpha endpoint.
        # Upward rounding retains the upper bound.
        value = w*log_bounds(b/a)[1]*log_bounds(2*(1-a))[1]
        nonsmooth_pairs_hi -= down(-value)
failed_smooth = mu_lo - nonsmooth_pairs_hi - mu_hi**2/2
assert failed_smooth > F(181,1000)
assert 2*failed_smooth > smooth_upper
print("Smooth endpoints failing an interior test have lower density > 0.181.")
print("Therefore the multiplier L=2 fails at C=100.")
