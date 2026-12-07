"""Davenport–Heilbronn: the Dirichlet coefficients of -f'/f are not of von Mangoldt type.

f(s) = sum c(n) n^{-s}, c periodic mod 5: c = (0, 1, xi, -xi, -1) on n = 0..4 (mod 5), with
xi = (sqrt(10 - 2 sqrt 5) - 2) / (sqrt 5 - 1).  This is the Davenport–Heilbronn function: it
satisfies f(s) = 5^{1/2 - s} 2 (2π)^{s-1} Γ(1-s) cos(πs/2) f(1-s) but has no Euler product.

-f'/f = sum b(n) n^{-s}, with b determined by  c(n) log n = sum_{d | n} b(d) c(n/d)  (c(1) = 1).
For a Dirichlet L-function the same recursion gives b(n) = χ(n) Λ(n): supported on prime powers,
|b(n)| <= log n.  The proof's weights λ(n) = Λ(n)(1 - χ_K(n)) on n ≡ 1 (q) inherit exactly
those two properties.  We measure both for DH.

A check, not part of the proof. It backs `ABC.md` (Where the arithmetic enters): the coefficients
of -f'/f are not supported on prime powers, the first exception being n = 6.

Run (Python 3 with NumPy; about a minute):

    python3 scripts/probes/numerics/dh_logderiv.py > scripts/probes/numerics/dh_logderiv.out
"""
import math
import numpy as np

N = 2_000_000
s5 = math.sqrt(5.0)
xi = (math.sqrt(10 - 2 * s5) - 2) / (s5 - 1)
cper = np.array([0.0, 1.0, xi, -xi, -1.0])
n = np.arange(N + 1)
c = cper[n % 5]
c[0] = 0.0
logn = np.zeros(N + 1); logn[1:] = np.log(n[1:])

# b(n) = c(n) log n - sum_{d | n, d < n} b(d) c(n/d)   (c(1) = 1)
b = c * logn
# sieve: for each d, subtract b(d) c(k) from b(d k) for k >= 2 -- process d in increasing order
for d in range(1, N // 2 + 1):
    bd = b[d]
    if bd == 0.0:
        continue
    ks = np.arange(2, N // d + 1)
    b[d * ks] -= bd * c[ks]

# prime-power indicator and von Mangoldt
spf = np.zeros(N + 1, dtype=np.int64)
for p in range(2, int(N ** 0.5) + 1):
    if spf[p] == 0:
        sl = spf[p * p::p]
        sl[sl == 0] = p
spf[(spf == 0)] = n[(spf == 0)]
# n is a prime power iff dividing out its smallest prime factor repeatedly gives 1
p = spf.copy()
p[0] = 1
mm = n.copy()
for _ in range(int(math.log2(N)) + 1):
    div = (mm % p == 0) & (mm > 1)
    mm[div] //= p[div]
is_pp = (mm == 1) & (n >= 2)

def P(*a):
    print(" ".join(str(x) for x in a))

P(f"DH log-derivative coefficients, N = {N}, xi = {xi:.12f}")
tol = 1e-9
nonpp = (~is_pp) & (n >= 2)
P("nonzero b(n) at non-prime-powers n<=N:", int(np.sum(np.abs(b[nonpp]) > tol)), "of", int(np.sum(nonpp)))
w = np.zeros(N + 1); w[1:] = 1.0 / n[1:]
mass_pp = float(np.sum(np.abs(b[is_pp]) * w[is_pp])); mass_np = float(np.sum(np.abs(b[nonpp]) * w[nonpp]))
P(f"sum |b(n)|/n over prime powers = {mass_pp:.4f}; over non-prime-powers = {mass_np:.4f}")
P("first non-prime-power n with b(n) != 0:", int(n[nonpp & (np.abs(b) > tol)][0]),
  " b =", float(b[n[nonpp & (np.abs(b) > tol)][0]]))
ratio = np.zeros(N + 1); ratio[2:] = np.abs(b[2:]) / logn[2:]
for X in [10**2, 10**3, 10**4, 10**5, 10**6, N]:
    if X <= N:
        k = int(np.argmax(ratio[2:X + 1])) + 2
        P(f"max_(n<={X}) |b(n)|/log n = {ratio[k]:.4g} at n = {k}")
# growth exponent: |b(n)| ~ n^(sigma0 - 1) where sigma0 = sup Re of zeros of f (> 1, DH has zeros in Re s > 1)
for X in [10**4, 10**5, 10**6]:
    if 2 * X <= N:
        blk = np.abs(b[X:2 * X]); P(f"max |b(n)| on [{X},{2*X}) = {blk.max():.4g}")
P("b(p) = c(p) log p at primes (checked):",
  bool(np.allclose(b[is_pp & (spf == n)], (c * logn)[is_pp & (spf == n)])))
