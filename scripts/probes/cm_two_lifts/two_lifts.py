"""Do the p-adic gains of theta lifts add when lifts are composed?  An exact computation on CM jets.

This script is not part of the proof and is not checked in Lean. It backs one sentence of `ABC.md`
(Where the multiplicity lives in the Lean): on jets of a CM theta function at inert primes, one lift
attains the predicted divisibility to within one, and the composite of several lifts attains the sum
of the single-lift gains.

Objects (a toy in rank, field and level; the jets themselves are exact):
* `E = Q(zeta_12) = K F` with `K = Q(i)`, `F = Q(sqrt 3)`, CM type `{id, sigma_5}`; `f = 2` places.
* `Jhat(a, b)`: the normalised `(a, b)`-jet at 0 of the theta function of the hermitian lattice `O_E`.
  All jets with `a + b <= 204` lie in `Q(sqrt 3)`; they are read from `jets.txt`, produced by
  `jets.gp` (PARI/GP, 1500 digits, recognised with `lindep`).
* A stage `X_n -> X_n'` (`X_n = O_E^n`, level one, principal class) on the weight
  `Sym^a (C^n) (x) Sym^b (C^n)`: the Schur-jet matrix
  `J[(alpha', beta'), (alpha, beta)] = sum_{A, B} prod_i multinom(alpha'_i; A_i.) multinom(beta'_i; B_i.)
  prod_ij Jhat(A_ij, B_ij)` over `n' x n` tables with these margins, restricted to the invariants of
  `mu_12 wr S_n` (orbit sums). This is the shape of `New.Data.schurJet` with the row fillings of
  `minorProd`. A composite of stages is the matrix product.
* Primes `p = 7 mod 12` (inert in `K`, partner map swapping the two places, inert in `F`). The
  predicted gain of one stage is `G = g_p(a, b) + g_p(b, a)`, `g_p(a, b) = sum_{e odd} (a/p^e - b)_+`
  (the shape of `New.Data.localPrimeSum`).

Output, part 1 (one jet): at the primes 7, 19, 31, 43 (all `p = 7 mod 12`), for every jet,
`v_p(Jhat(a, b)) - G_p(a, b)`; the claim checked is `v_p >= G_p - 1` for every jet, with
`v_p = ceil(G_p) - 1` on the edge `b = 0`.

Output, part 2 (composites), per run: the valuations of the elementary divisors over `Z_p[sqrt 3]` of every stage and every
composite, and for each composite the trivial lower bound
`sum over its stages of (the sum of the d least elementary divisors of that stage)`,
with `d` the dimension of the space of forms at the source, which the `d`-th determinantal divisor
of a product always meets (`v(D_d(BA)) >= v(D_d(B)) + v(D_d(A))`). The summary counts, among composites through strictly
increasing ranks, how many attain this bound exactly.

Run (Python 3.10 or later, standard library only; about fifteen minutes):

    python3 scripts/probes/cm_two_lifts/two_lifts.py > scripts/probes/cm_two_lifts/two_lifts.out
"""
import math
import os
import time
from fractions import Fraction
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__))

# (p, chain of ranks, a, b[, precision]): the runs reported in two_lifts.out.
RUNS = [
    (7, [1, 2, 3, 4], 96, 0), (7, [2, 2, 2], 96, 0),
    (7, [1, 2, 3, 4], 144, 0), (7, [2, 2, 2], 144, 0), (7, [3, 3, 3], 144, 0),
    (7, [1, 2, 3, 4], 192, 0), (7, [2, 2, 2, 2], 192, 0), (7, [3, 3, 3], 192, 0, 5000),
    (7, [1, 2, 3], 91, 1), (7, [2, 2, 2], 91, 1),
    (7, [1, 2, 3], 187, 1), (7, [2, 2, 2], 187, 1),
    (7, [1, 2, 3], 98, 2), (7, [2, 2, 2], 98, 2),
    (7, [1, 2, 3], 194, 2),
    (19, [1, 2, 3, 4], 192, 0), (19, [2, 2, 2], 192, 0), (19, [1, 2, 3], 187, 1),
    (31, [1, 2, 3, 4], 192, 0),
]
PRECISION = 1500  # work modulo p^PRECISION unless a run gives its own


def load_jets(path=os.path.join(HERE, 'jets.txt')):
    """`Jhat(a, b) = (x + y sqrt 3) / den`, one line `a b x y den log10(residual) log10(height)` each."""
    jets = {}
    for line in open(path):
        a, b, x, y, den, _res, _ht = line.split()
        jets[(int(a), int(b))] = (int(x), int(y), int(den))
    return jets


def vp(n, p):
    if n == 0:
        return math.inf
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def g(p, a, b, emax=40):
    """`g_p(a, b) = sum_{e odd} (a/p^e - b)_+`."""
    s = Fraction(0)
    for e in range(1, emax, 2):
        t = Fraction(a, p ** e) - b
        if t > 0:
            s += t
    return s


class Ring:
    """`Z_p[sqrt 3] / p^N` for `p` inert in `Q(sqrt 3)`; elements are pairs `(x, y) = x + y sqrt 3`."""

    def __init__(self, p, N, jets):
        self.p, self.N, self.q = p, N, p ** N
        self.jet = {}
        for key, (x, y, d) in jets.items():
            di = pow(d, -1, self.q)
            self.jet[key] = (x * di % self.q, y * di % self.q)

    def mul(self, u, v):
        return ((u[0] * v[0] + 3 * u[1] * v[1]) % self.q, (u[0] * v[1] + u[1] * v[0]) % self.q)

    def add(self, u, v):
        return ((u[0] + v[0]) % self.q, (u[1] + v[1]) % self.q)

    def smul(self, c, u):
        return (c * u[0] % self.q, c * u[1] % self.q)

    def val(self, u):
        return min(vp(u[0], self.p), vp(u[1], self.p), self.N)

    def inv_unit(self, u):
        n = (u[0] * u[0] - 3 * u[1] * u[1]) % self.q
        ni = pow(n, -1, self.q)
        return (u[0] * ni % self.q, -u[1] * ni % self.q)


ZERO, ONE = (0, 0), (1, 0)


def compositions(total, n):
    if n == 1:
        yield (total,)
        return
    for k in range(total + 1):
        for rest in compositions(total - k, n - 1):
            yield (k,) + rest


def admissible(n, a, b):
    """Pairs `(alpha, beta)` of length `n`, sums `a` and `b`, with `alpha_j + 5 beta_j = 0 mod 12`."""
    out = []
    for beta in compositions(b, n):
        res = [(-5 * bj) % 12 for bj in beta]
        base = sum(res)
        if base > a or (a - base) % 12:
            continue
        for lam in compositions((a - base) // 12, n):
            out.append((tuple(12 * l + r for l, r in zip(lam, res)), beta))
    return out


def orbits(n, a, b):
    """`S_n`-orbits of admissible monomials: a basis of the forms on `X_n`."""
    orb = {}
    for al, be in admissible(n, a, b):
        orb.setdefault(tuple(sorted(zip(al, be), reverse=True)), []).append((al, be))
    return sorted(orb, reverse=True), orb


def multinom(t):
    r, s = 1, 0
    for k in t:
        s += k
        r *= math.comb(s, k)
    return r


def stage_matrix(R, n, n2, a, b):
    """The lift `forms(X_n) -> forms(X_n2)`: rows are orbits for `n2`, columns orbits for `n`."""
    keys1, orb1 = orbits(n, a, b)
    keys2, _ = orbits(n2, a, b)
    row_cache = {}

    def row_choices(ra, rb):
        if (ra, rb) not in row_cache:
            lst = []
            for A, B in admissible(n, ra, rb):
                w = R.smul(multinom(A) * multinom(B) % R.q, ONE)
                for x, y in zip(A, B):
                    w = R.mul(w, R.jet[(x, y)])
                lst.append((A, B, w))
            row_cache[(ra, rb)] = lst
        return row_cache[(ra, rb)]

    M = []
    for k2 in keys2:
        @lru_cache(maxsize=None)
        def fill(i, rem):
            if i == n2:
                return ONE if all(x == 0 and y == 0 for x, y in rem) else ZERO
            tot = ZERO
            ra, rb = k2[i]
            for A, B, w in row_choices(ra, rb):
                new = []
                for (x, y), u, v in zip(rem, A, B):
                    if u > x or v > y:
                        break
                    new.append((x - u, y - v))
                else:
                    sub = fill(i + 1, tuple(new))
                    if sub != ZERO:
                        tot = R.add(tot, R.mul(w, sub))
            return tot

        row = []
        for k1 in keys1:
            tot = ZERO
            for al, be in orb1[k1]:
                tot = R.add(tot, fill(0, tuple(zip(al, be))))
            row.append(tot)
        M.append(row)
    return M


def matmul(R, X, Y):
    Z = [[ZERO] * len(Y[0]) for _ in range(len(X))]
    for i in range(len(X)):
        for k in range(len(Y)):
            if X[i][k] == ZERO:
                continue
            for j in range(len(Y[0])):
                if Y[k][j] != ZERO:
                    Z[i][j] = R.add(Z[i][j], R.mul(X[i][k], Y[k][j]))
    return Z


def smith_vals(R, M):
    """Valuations of the elementary divisors (sorted), and the number found zero to working precision."""
    M = [list(r) for r in M]
    nr, nc = len(M), len(M[0])
    out, null, lost = [], 0, 0
    for step in range(min(nr, nc)):
        v, i0, j0 = min((R.val(M[i][j]), i, j) for i in range(step, nr) for j in range(step, nc))
        if v >= R.N - lost - 5:
            null += 1
            continue
        M[step], M[i0] = M[i0], M[step]
        for r in M:
            r[step], r[j0] = r[j0], r[step]
        pv = R.p ** v
        piv = M[step][step]
        ui = R.inv_unit((piv[0] // pv, piv[1] // pv))
        for i in range(step + 1, nr):
            e = M[i][step]
            if e == ZERO:
                continue
            mlt = R.mul((e[0] // pv, e[1] // pv), ui)
            for j in range(step, nc):
                t = R.mul(mlt, M[step][j])
                M[i][j] = ((M[i][j][0] - t[0]) % R.q, (M[i][j][1] - t[1]) % R.q)
        for j in range(step + 1, nc):
            M[step][j] = ZERO
        out.append(v)
        lost += v
    return sorted(out), null


def single_jets(jets):
    """Part 1: one jet against the predicted gain `G = g_p(a, b) + g_p(b, a)`."""
    print('Part 1: one jet, v_p(Jhat(a,b)) against G_p(a,b)')
    for p in [7, 19, 31, 43]:
        diffs, edge = [], []
        for (a, b), (x, y, d) in sorted(jets.items()):
            if a + b == 0:
                continue
            v = min(vp(x, p), vp(y, p)) - vp(d, p)  # p is inert in Q(sqrt 3)
            G = g(p, a, b) + g(p, b, a)
            diffs.append(v - G)
            if b == 0:
                edge.append(v == math.ceil(G) - 1)
        print(f'p={p}: {len(diffs)} jets, min(v - G) = {float(min(diffs)):.2f}, max(v - G) = {float(max(diffs)):.2f}, '
              f'jets with v < G - 1: {sum(1 for t in diffs if t < -1)}; '
              f'edge b = 0: v = ceil(G) - 1 for {sum(edge)} of {len(edge)}')
    print()


def fmt(vals, null):
    return str(vals) + (f' (+{null} zero)' if null else '')


def run(jets, p, ranks, a, b, precision=PRECISION):
    """Print stages and composites; return `(source rank, increasing?, excess over the bound)` per composite."""
    R = Ring(p, precision, jets)
    G = float(g(p, a, b) + g(p, b, a))
    mats, stage_vals, rows = [], [], []
    for n, n2 in zip(ranks, ranks[1:]):
        t0 = time.time()
        M = stage_matrix(R, n, n2, a, b)
        sv, null = smith_vals(R, M)
        mats.append(M)
        stage_vals.append(sv)
        print(f'p={p} (a,b)=({a},{b}) stage {n}->{n2}: {len(M)}x{len(M[0])}, G={G:.2f}, '
              f'elementary divisors {fmt(sv, null)}  [{time.time() - t0:.1f}s]', flush=True)
    for i in range(len(mats)):
        C = mats[i]
        for j in range(i + 1, len(mats)):
            C = matmul(R, mats[j], C)
            sv, null = smith_vals(R, C)
            d = len(mats[i][0])
            bound = sum(sum(stage_vals[s][:d]) for s in range(i, j + 1))
            excess = sum(sv) - bound if not null else None
            chain = ranks[i:j + 2]
            increasing = all(x < y for x, y in zip(chain, chain[1:]))
            rows.append((increasing, excess))
            print(f'p={p} (a,b)=({a},{b}) composite {"->".join(map(str, chain))}: {j - i + 1}G={(j - i + 1) * G:.2f}, '
                  f'elementary divisors {fmt(sv, null)}; sum {sum(sv)}, bound {bound}, excess {excess}',
                  flush=True)
    return rows


def main():
    jets = load_jets()
    single_jets(jets)
    print('Part 2: composites of lifts')
    allrows = []
    for p, ranks, a, b, *prec in RUNS:
        allrows += run(jets, p, ranks, a, b, *prec)
    inc = [e for i, e in allrows if i]
    print()
    print(f'Composites through strictly increasing ranks: {len(inc)}')
    for e in sorted(set(inc), key=lambda x: (x is None, x)):
        print(f'  excess {e}: {inc.count(e)}')
    eq = [e for i, e in allrows if not i]
    print(f'Composites through equal ranks: {len(eq)}; excess values {sorted(set(eq), key=lambda x: (x is None, x))}')


if __name__ == '__main__':
    main()
