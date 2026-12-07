\\ jets.gp -- exact theta jets for two_lifts.py (PARI/GP; not part of the proof).
\\
\\ E = Q(zeta_12) = K.F, K = Q(i), F = Q(sqrt 3), CM type {tau1 = id, tau2 = sigma_5} (both fix i;
\\ tau2 sends omega to omega^2). For the hermitian lattice O_E,
\\   Theta(a,b) = sum_{lam in O_E} tau1(lam)^a tau2(lam)^b exp(-Pi (|tau1 lam|^2 + |tau2 lam|^2)),
\\ the (a,b)-jet at z = 0 of F(z1,z2) = sum_lam exp(-Pi h(lam) + z1 tau1(lam) + z2 tau2(lam)), and
\\   Jhat(a,b) = Theta(a,b)/Theta(0,0) * (2 Pi/Omega)^(a+b),  Omega = Gamma(1/4)^2/(2 sqrt(2 Pi)),
\\ the real period of y^2 = x^3 - x. Writing lam = x + y omega with x, y in Z[i], x' = x - y/2 and
\\ s = i sqrt(3)/2: tau1 lam = x' + s y, tau2 lam = x' - s y, h = 2|x'|^2 + (3/2)|y|^2, so the
\\ four-dimensional sum splits into two two-dimensional ones over the cosets of 2 Z[i].
\\
\\ Every jet with a + b <= NMAX and a + 5b = 0 mod 12 (the others vanish) is computed to PREC digits
\\ and recognised in Q(sqrt 3) with lindep. Each line of jets.txt is
\\   a b x y den log10(residual) log10(height),   Jhat(a,b) = (x + y sqrt 3)/den,
\\ with -99999 for a zero residual.
\\
\\ Run from this directory (PARI/GP; run with 2.17.4, under a minute):
\\   rm -f jets.txt && gp -q jets.gp

PREC = 1500; NMAX = 204;
default(realprecision, PREC);
default(parisizemax, 16000000000);
B = PREC*log(10) + 40;

\\ P[e](n) = sum_{x' in Z[i] - eps/2} x'^n exp(-2 Pi |x'|^2),
\\ Q[e](k) = sum_{y in eps + 2 Z[i]} y^k exp(-(3 Pi/2) |y|^2), eps running over Z[i]/2Z[i].
epsl = [[0,0],[1,0],[0,1],[1,1]];
P = vector(4, e, vector(NMAX+1)); Q = vector(4, e, vector(NMAX+1));
{
for(e = 1, 4,
  my(e1 = epsl[e][1], e2 = epsl[e][2], M, acc, x, w);
  M = ceil(sqrt(B/(2*Pi))) + 2; acc = vector(NMAX+1);
  for(m = -M, M, for(n = -M, M,
    x = (m - e1/2) + (n - e2/2)*I;
    if(2*Pi*norm(x) > B, next);
    w = exp(-2*Pi*norm(x)) + 0.*I;
    for(k = 0, NMAX, acc[k+1] += w; w *= x)));
  P[e] = acc;
  M = ceil(sqrt(B/(6*Pi))) + 2; acc = vector(NMAX+1);
  for(m = -M, M, for(n = -M, M,
    x = (e1 + 2*m) + (e2 + 2*n)*I;
    if(3*Pi/2*norm(x) > B, next);
    w = exp(-3*Pi/2*norm(x)) + 0.*I;
    for(k = 0, NMAX, acc[k+1] += w; w *= x)));
  Q[e] = acc);
}
s = I*sqrt(3)/2;
PQ = matrix(NMAX+1, NMAX+1, n, k, sum(e = 1, 4, P[e][n]*Q[e][k]));
{Theta(a,b) = sum(k = 0, a+b, sum(j = max(0, k-b), min(a, k),
  binomial(a,j)*binomial(b,k-j)*(-1)^(k-j)) * s^k * PQ[a+b-k+1, k+1]);}
Omega = gamma(1/4)^2/(2*sqrt(2*Pi));
T00 = real(Theta(0,0));
Jhat(a,b) = Theta(a,b)/T00*(2*Pi/Omega)^(a+b);

s3 = sqrt(3);
{
for(n = 0, NMAX, for(b = 0, n, my(a = n - b, r, v, res);
  if((a + 5*b) % 12, next);
  r = Jhat(a,b);
  if(abs(imag(r)) > 10^(-PREC+250)*max(1, abs(r)), error("jet not real: ", [a,b]));
  r = real(r);
  v = lindep([r, 1, s3]);
  if(v[1] < 0, v = -v);
  res = abs(v[1]*r + v[2] + v[3]*s3);
  write("jets.txt", a, " ", b, " ", -v[2], " ", -v[3], " ", v[1], " ",
    if(res == 0, -99999, round(log(res)/log(10))), " ",
    round(log(abs(v[1]) + abs(v[2]) + abs(v[3]))/log(10)))));
}
quit;
