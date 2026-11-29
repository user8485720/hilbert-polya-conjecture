# Independent first-zero identification from the theta kernel

Let $G(z)=\xi(1/2+16\sqrt z)$. The functional equation makes $G$ entire. An exact count in the unit disk gives one simple negative real root. The corresponding positive ordinate belongs to

$$
(14.13472514173469379045725198,\;14.13472514173469379045725199).
$$

Every nontrivial zeta zero $s=\beta+it$ with $|t|\le15$ satisfies
$|(s-1/2)^2|\le15^2+1/4<256$. Hence the count includes all possible off-line and on-line competitors below this ordinate. The calculation starts with the full interval $[0,16]$ and uses no zero table. This independently identifies the first mode for comparisons with a prime-moment approximation. The [prime-moment calculation](prime_moment_operator.md#a-six-point-quadrature-and-the-first-zeta-ordinate) derives its own enclosure and uses this count as an independent comparison.

## Integral and quadrature

Write
$$
G(z)=\int_{\mathbb R}\Phi(u)\cosh(16u\sqrt z)\,du,\qquad
\Phi(u)=2 e^{u/2}\sum_{n\ge1} a(2a-3)e^{-a},\quad a=\pi n^2 e^{2u}.
$$
The theta transformation gives $\Phi(-u)=\Phi(u)$. Its series converges locally uniformly on $|\operatorname{Im}u|<\pi/4$, so evenness holds there by analytic continuation. [Romik, equations (1.8)–(1.11)](https://arxiv.org/pdf/1902.06330)

Use the full-line trapezoidal rule with mesh $h=1/128$. For $f_z(u)=\Phi(u)\cosh(16u\sqrt z)$, translation of the Fourier integral to the lines $\operatorname{Im}u=\pm 1/4$ gives $|\widehat f_z(\omega)|\le M e^{-|\omega|/4}$, in the angular-frequency convention. Poisson summation bounds the quadrature error by $2M/(e^{2\pi/(4h)}-1)$. Uniform bounds below justify the contour translations and Poisson summation.

For $u=x+iy$, $x\ge0$, $|y|\le1/4$, set $X=e^{2x}$. Since $\pi\cos(2y)>2$, the modulus of each kernel summand is bounded by $64n^4X^{9/4}e^{-2n^2X}$. Here $4\pi^2+6\pi<64$. For $|z|\le1$ the cosh factor has modulus at most $e^{16x+4}$. The inequalities $2n^2X\ge n^2+X$ and $\sum n^4e^{-n^2}\le\sum n^4 2^{-n}=150$, together with evenness, give on each horizontal line
$$
\int_{\mathbb R}|f_z(x+iy)|dx
\le64\cdot150e^4\int_1^\infty X^{37/4}e^{-X}dX
\le64\cdot150e^4\,10!<10^{13}.
$$
Thus the mesh error is less than $10^{-69}$.

Two truncations give the finite node sum.

* At real nodes $u>3$, use $3n^2X\ge n^2+2X$. The integrand is bounded by $64\cdot150\exp(g(u))$, with $g(u)=20.5u-2e^{2u}$. For $u\ge3$, $g'(u)<-100$ and $g(3)<-738$. The sum over both discarded tails, with the mesh weight, is at most $2h\,64\cdot150 e^{g(3)}/(e^{100h}-1)<10^{-300}$.
* At the retained nonnegative nodes $0\le u\le3$, the terms with $n\ge11$ have absolute sum bounded by $64e^{61.5}\sum_{n\ge11}n^4e^{-3n^2}\le128 e^{61.5}11^4e^{-363}$. The ratio of successive terms is below $1/2$. All mirrored node weights sum to $6+h<7$, so this error is below $10^{-120}$.

The program allows $10^{-60}$ for these three analytic errors together.

## Polynomial and disk count

At each retained node the code sums the cosh series through $k=48$, using
$(16u)^{2k}z^k/(2k)!$.
The omitted coefficient at $k=49$ is enclosed at every node. For all subsequent terms the ratio bound $48^2/(99\cdot100)<1/4$ gives a remainder no larger than $4/3$ times that first omitted coefficient, since the kernel at each retained node is positive. The two adjacent alternating partial sums for $\arctan(1/5)$ and $\arctan(1/239)$ enclose $\pi$ by Machin's identity. Positive sums, products, and quotients use directed 75-digit decimal arithmetic. Each correctly rounded decimal exponential is widened by one adjacent representable number on the required side. The resulting coefficient intervals are replaced by rational centers of denominator $10^{42}$. The sum of their outward error bounds and both remainders gives
$$
\sup_{|z|\le1}|G(z)-P(z)|<10^{-39}.
$$

To lower-bound $|P(e^{it})|$, expand its square as a real polynomial in $y=1+\cos t$ by the Chebyshev recurrence. With power coefficients $c_j$ and degree $d$, its Bernstein coefficients on $[0,2]$ are $b_k=\sum_{j\le k}c_j2^j\binom{k}{j}/\binom d j$. Exact rational arithmetic verifies that their minimum equals $c_0$, attained at $t=\pi$, yielding $|P(e^{it})|\ge |P(-1)|>0.000768697$. Rouché's theorem transfers the zero count.

To count polynomial zeros set $P^*(z)=z^dP(1/z)$, with real coefficients. If its constant and leading coefficients $a,b$ satisfy $|a|>|b|$, the polynomial $aP-bP^*$ has smaller degree and the same count by Rouché. When $|a|<|b|$, perform this reduction on the reciprocal polynomial and complement its count to $d$. Boundary nonvanishing is preserved at each reduction and every strict comparison is checked with integers. The recursion yields one root in the disk, with multiplicity. Exact rational bisection of $P(-(t/16)^2)$ with the uniform error bound gives opposite signs for $G$ at the quoted endpoints. The resulting root is simple because the entire disk count is one.

Run `python3 -I first_zero_rouche.py` from this directory with Python 3.9 or later. The [verifier](first_zero_rouche.py) uses only the standard library.
