# A short-interval test for the Möbius remainder

Can repeated Möbius inversion force the untwisted prime error down to square-root size? There is an exact recursion from smaller arguments, but it reproduces every zeta-zero mode with coefficient one. A different test measures the cancellation needed in a finite sum. At scale $N$ it uses at most $512\log N$ quotients per evaluation. Its coefficients can be chosen using only ordinary primes, integer factorization and real arithmetic.

Fix $B>0$. For every sufficiently large integer $N$, take $U=\lfloor N(1+(\log N)^{-B})\rfloor$. Choose $0\le a_d\le1$ equal to one for $d\le N$ and zero for $d>U$. In the intervening band allow a nonzero weight only at primes $p$ and at twice primes $2p$. Write $c_d=a_d\mu(d)$ and impose
$$
 P(s)=\sum_{d\le U}c_d d^{-s},\qquad
 P(0)=-2,\quad P(1/2)=P(1)=0,\quad P'(1)=1.                 \tag{1}
$$
Among feasible choices minimize $\max_{N<d\le U}a_d$. The construction below proves feasibility. Any minimizer gives the same growth exponent in the following test.

Define $F_N(y)=\mathbf1_{y\ge1}-\sum_{d\le U}c_d\lfloor y/d\rfloor$. On the interval of integration one can calculate it from
$$
 F_N(y)=\sum_{j\le y/N}\ \sum_{N<d\le y/j}(1-a_d)\mu(d).
$$
This follows from $\mu*1=\mathbf1_{\{1\}}$. For $[v]_\pm=\max(\pm v,0)$ put
$$
 I_N^\pm=\int_N^{512N\log N}[F_N(y)]_\pm\,\frac{dy}{y^{3/2}}.
$$
The integrand apart from the weight is constant between successive integers. Outside the intervals $[jN,jU]$ the inner sum is simply $M(y/j)+2$, since the total edge coefficient is $-2-M(N)$. In particular $F_N(y)=M(y)+2$ for $U\le y<2N$. On the whole test interval the exceptional intervals have total logarithmic measure $O((\log N)^{1-B})$.

For each nontrivial zero $\rho=\beta+i\gamma$ with $\beta\ge1/2$ and $|\gamma|\le32\log N$, the finite data satisfy
$$
 N^{\beta-1/2}\le |\rho|\big(2\min(I_N^+,I_N^-)+3\big).        \tag{2a}
$$
Write $\Delta=\sup_\rho|\Re\rho-1/2|$. For either sign,
$$
 \lim_{N\to\infty}\frac{\log(1+I_N^\pm)}{\log N}=\Delta.       \tag{2}
$$
In particular, a subpower upper bound for either sign along one unbounded sequence would prove [positivity in every fixed cone](prime_moment_operator.md#positivity-on-cones-suffices). The unconditional upper estimate obtained below is $I_N^\pm\ll_B\sqrt N\exp(-c\sqrt{\log N})$ for some $c>0$.

## Choosing the coefficients in the short interval

Set $\eta=(\log N)^{-B}$ and $f(x)=(1,x^{-1/2},x^{-1},x^{-1}\log x)$. Work in the coordinates
$$
 \left(P(0)/N,\ P(1/2)/\sqrt N,\ P(1),\ -P'(1)-(\log N)P(1)\right).
$$
The target is $(-2/N,0,0,-1)$. Each permitted edge weight contributes $a_d\mu(d)f(d/N)/N$. Let $v_N$ denote the difference between the target and the vector from the hard cutoff at $N$.

The unconditional bound $M(t)=\sum_{n\le t}\mu(n)\ll t\exp(-c_0\sqrt{\log t})$ gives $\|v_N\|\ll\exp(-c_1\sqrt{\log N})$ by partial summation. For the last two coordinates use $\sum\mu(n)/n=0$ and $\sum\mu(n)\log(n)/n=-1$, obtained by taking the value and derivative of $1/\zeta(s)$ at $1$. The bound for $M$ gives convergence of both series and absorbs the logarithm in the fourth coordinate. [Lee and Leong, bounds for the Mertens function](https://arxiv.org/abs/2208.06141)

The possible edge corrections form a compact convex set containing a ball about zero of radius $r_N\gg\eta^4/\log N$. To see this, take any real unit vector $w$. On $x=1+\eta u$, $0\le u\le1$, the cubic Taylor polynomial for $w\cdot f(x)$ has a coefficient of magnitude at least $c\eta^3$. Indeed the four jets at $x=1$ are independent. Changing variable to $\log x$ gives the confluent Vandermonde for $1,e^{-v/2},e^{-v},ve^{-v}$. On the space of cubics the supremum norm controls the coefficients and the derivative norm. Thus on a subinterval of $u$ of absolute positive length the cubic has a fixed sign and magnitude $\gg\eta^3$. Its uniform Taylor error is $O(\eta^4)$. The corresponding interval of integers contains $\gg N\eta/\log N$ primes and as many twice primes, by the quantitative prime number theorem applied also at half its endpoints. Selecting the primes when $w\cdot f$ is negative and the twice primes when it is positive gives support at least $r_N$ in direction $w$. Separation gives the claimed ball. [Johnston and Yang, prime number theorem estimates](https://arxiv.org/abs/2204.01980)

Scaling the ball shows that weights bounded by $\|v_N\|/r_N$ suffice for large $N$. This proves (1) and the same bound for every minimizer. The edge weights may vary from one integer to the next. The [four monotone cutoffs](mobius_prime_bounds.md#removing-the-short-divisors-from-the-ordinary-prime-integral) give a different representation, useful when only a few summatory Möbius values per quotient are desired.

## The Mellin integral and the recursion

The function $F_N$ vanishes on $0<y\le N$. For $y\ge1$ it is the mean-zero periodic sum $-\sum c_d(1/2-\{y/d\})$, by $P(1)=0$ and $P(0)=-2$. For $\Re s>0$,
$$
 \int_1^\infty F_N(y)y^{-s-1}\,dy=\frac{1-\zeta(s)P(s)}s.      \tag{3}
$$
Direct integration proves this first for $\Re s>1$. Boundedness gives holomorphy on the larger half-plane, with the removable value at $s=1$ supplied by (1).

For example, let $\psi(t)=\sum_{n\le t}\Lambda(n)$, and let $R(t)$ be $\psi(t)-\sum_dc_d\log(\lfloor t/d\rfloor!)$. Then
$$
 R(t)=\int_{(0,t/N]}F_N(t/v)\,d(\psi(v)-v).
$$
Indeed the atoms give $R(t)$ by $1*\Lambda=\log$, and the continuous part is $t\int_N^\infty F_N(y)y^{-2}dy=0$ by (3) at $1$. For every nontrivial zero $\rho$, replacing $d(\psi(v)-v)$ by $d(v^\rho)$ gives exactly $t^\rho$, by (3) at $\rho$. Iterating this recursion preserves the amplitude of each such mode.

## Localizing the test

Set $Z=128U\log N$ and $k=\lfloor Z/(8U)\rfloor$. Let $H(v)$ be the distribution function of one plus the sum of $k+1$ independent uniform variables on $[0,1/(k+1)]$. It rises from zero at $1$ to one at $2$. Uniformly for $1/2\le\sigma=\Re s\le1$ and $|\Im s|\le32\log N$,
$$
 \left|\int_1^\infty H(y/Z)F_N(y)y^{-s-1}dy\right|\le N^{-2}.   \tag{4}
$$
For the proof extend $h(v)=H(v)v^{-s-1}$ by zero on $v<1$. Differentiating $j$ different box factors gives $\|H^{(j)}\|_\infty\le(2(k+1))^j$ for $j\le k$. Their differentiated measures each have total variation $2(k+1)$. For $j\ge1$ these derivatives are supported in $[1,2]$. Here $2(k+1)\le3k$ and $|(s+1)\cdots(s+l)|\le(4k)^l$ for $l\le k$ and large $N$. The product rule gives $\|h^{(k)}\|_1\le(7k)^k$, since the term with no derivative on $H$ has integral multiplier at most $\int_1^\infty v^{-\sigma-k-1}dv\le1$. Integration by parts in the Fourier convention $e^{-2\pi i\xi v}$ now gives
$$
 |\widehat h(mZ/d)|\le (2|m|)^{-k}\qquad(d\le U,\ m\ne0).
$$
The periodic sawtooth has Fourier coefficients of magnitude $1/(2\pi|m|)$ at its nonzero harmonics. Sum this bound against its finite Fejér means, then pass to the limit by dominated convergence. After scaling, the whole left side of (4) is at most $UZ^{-\sigma}2^{-k}\zeta(k+1)/\pi\le N^{-2}$ for large $N$.

The complementary weight $G(y)=1-H(y/Z)$ is between zero and one and vanishes for $y\ge2Z\le512N\log N$. For a fixed zero $\rho$ with $\delta=\Re\rho-1/2>0$, equations (3) and (4) give
$$
 \int_N^{2Z}G(y)|F_N(y)|y^{-3/2}dy
 \ \ge\ N^\delta\big(1/|\rho|-N^{-2}\big)
$$
whenever $|\Im\rho|\le32\log N$. Indeed the complex Mellin integral at $\rho$ has modulus $1/|\rho|$ before truncation. At $s=1/2$ the signed real integral differs from $2$ by at most $N^{-2}$ because $P(1/2)=0$. Taking the half sum and half difference gives (2a), also at $\delta=0$. Each fixed zero eventually enters the height range, so taking the supremum gives the lower exponent in (2) for each sign. The nonnegative logarithm gives the lower bound zero if $\Delta=0$.

## Upper estimates

The expression by quotients gives, for $N\le y\le512N\log N$,
$$
 |F_N(y)|\le 512\log N\left(2\sup_{N\le t\le512N\log N}|M(t)|
                +N\max_{N<d\le U}a_d\right)
$$
for large $N$. The unconditional Mertens estimate and the bound on the minimizing weights give the stated upper bound for $I_N^\pm$.

To identify the exponent, write $\vartheta=1/2+\Delta$. For $\vartheta<1$, the classical contour argument gives $M(t)\ll_\epsilon t^{\vartheta+\epsilon}$. Briefly, in a disk about $2+iT$ bounded away from $\Re s=\vartheta$, the polynomial strip bound for $\zeta$ and Borel–Carathéodory give $\log\zeta=O(\log T)$ on a slightly smaller disk. On an inner disk in $\Re s>1$, Euler convergence gives $O(1)$. Hadamard's three-circles theorem then gives $\log\zeta=O((\log T)^a)$, $a<1$, along each fixed segment from $\sigma+iT$ to $2+iT$, $\sigma>\vartheta$. Thus $1/\zeta\ll_{\sigma,\epsilon}T^\epsilon$ on the segment at large heights. Truncated Perron inversion at half-integers, to height $t^2$ and shifted to $\sigma$, gives the bound for $M$ after letting $\sigma$ approach $\vartheta$. This argument uses the supremum of the zero real parts as a parameter.

Partial summation with that estimate now gives $\|v_N\|\ll_\epsilon N^{\vartheta-1+\epsilon}$. The ball radius costs only powers of $\log N$, so $\max_{N<d\le U}a_d\ll_{\epsilon,B} N^{\vartheta-1+\epsilon}$. The quotient bound gives $I_N^\pm\ll_{\epsilon,B}N^{\Delta+\epsilon}$. At $\vartheta=1$ the unconditional estimate already suffices. This completes (2). Bounding either integral by $N^{o(1)}$ directly from the signed Möbius sums remains open.
