# Liouville correlations and the untwisted prime sums

The Liouville function $\lambda(n)=(-1)^{\Omega(n)}$ records the parity of the number of prime factors, counted with multiplicity. Its divisor sum counts squares. This identity locates a point near the square-root bias in each of a family of intervals. A different test isolates the pairs of integers whose correlations still matter for positivity on every cone.

## The square-divisor identity

Write $*$ for Dirichlet convolution. At each prime power the alternating sum of the divisors' signs gives
$$
 \lambda*1=\mathbf1_{\rm square},\qquad
 (\lambda*\log)(n)=(\mathbf1_{\rm square}*\Lambda)(n)
       =\sum_{r^2\mid n}\Lambda(n/r^2)\ \ge0 .
$$
The second identity uses $\log=1*\Lambda$. If $\lambda(n)=-1$, pairing $d$ with $n/d$ gives the same nonnegative coefficient as
$\sum_{d\mid n,\,d\le\sqrt n}\lambda(d)(\log n-2\log d)$. It equals $(v_p(m)+1)\log p$ for $n=pm^2$ with $p$ prime. For a square $n=m^2$ the convolution equals $\log m$, and it vanishes on all other integers. Möbius inversion on the square divisors recovers $\Lambda$ exactly.

This identity explains why some weighted Liouville sums already admit square-root estimates. For example, expanding the denominator gives
$$
 \sum_{n\ge1}\frac{\lambda(n)}{e^{\pi n/X}-1}=\sum_{r\ge1}e^{-\pi r^2/X}.
$$
As $X\to\infty$ the right side is asymptotic to $\sqrt X/2$. The Mellin transform of the weight contains $\zeta(s)$, which cancels the denominator of the Liouville Dirichlet series $\zeta(2s)/\zeta(s)$. The test below retains that denominator. [Brent and van de Lune, §2](https://arxiv.org/abs/1112.4911)

## Where the ordinary summatory function reaches its square-root bias

Write $L(y)=\sum_{n\le y}\lambda(n)$ and $c=1/\zeta(1/2)$. For every sufficiently large $X$ there is an integer $N\in[X,2X\log X]$ with
$$
 \left|L(N)-1-c\sqrt N\right|\le\tfrac12+O(X^{-1/2}).
$$
This gives a point in each stated interval where the ordinary, unsmoothed sum is within rounding error of its square-root bias. The proof uses the positive test function method from the window argument and the ordinary Gaussian identities. [Positive test functions](../../lean/src/New/Endgame/OneSidedCriterion.lean#L40) · [Gaussian Mellin transform](../../lean/src/Lib/Analytic/DirichletTheta/MellinTheta.lean#L22) · [Gaussian Poisson summation](../../lean/src/Lib/Analytic/DirichletTheta/MellinTheta.lean#L38)

Put $q(t)=\sum_{k\ge1}e^{-\pi k^2 e^{2t}}$, $g=q''+q'$ and $K(v)=g(-v)$. For $t\ge0$ each term of $g(t)$ is $(4a^2-6a)e^{-a}>0$, with $a=\pi k^2e^{2t}$. Gaussian Poisson summation gives $q(-t)=e^t q(t)+(e^t-1)/2$, hence $g(-t)=e^t g(t)$. In particular $K>0$ everywhere, with $K(v)(1+e^{-v})\ll\exp[-(\pi/2)e^{2|v|}]$ for large $|v|$. Two integrations by parts for $\Re s>1$ give
$$
 \int_{\mathbb R}K(v)e^{-sv}\,dv=s(s-1)\int_{\mathbb R}q(t)e^{st}\,dt
 =\tfrac12 s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)=\xi(s).
$$
The tail bound makes the transform entire, so the identity also gives its values at $0$ and $1/2$.

Set $x=e^u$. In $(K*L(e^\cdot))(u)$ the term $\lambda(n)$ is multiplied by the integral of $K$ over $v\le\log(x/n)$. This integral equals $-(q'+q)(\log(n/x))$. Expanding it as a sum over $m$, then grouping by the product $mn$, gives
$$
 (K*L(e^\cdot))(u)=\sum_{m,n\ge1}\lambda(n)
 \big(2\pi(mn/x)^2-1\big)e^{-\pi(mn/x)^2}
 =\sum_{r\ge1} f(r/\sqrt x),\qquad
 f(y)=(2\pi y^4-1)e^{-\pi y^4}.
$$
Both sums converge absolutely for fixed $x$. The square-divisor identity gives the second equality. Here $f$ is even and Schwartz, $f(0)=-1$, and $\int_0^\infty f(y)\,dy=-\Gamma(1/4)/(8\pi^{1/4})=c\,\xi(1/2)$. Poisson summation therefore gives
$$
 (K*L(e^\cdot))(u)=c\,\xi(1/2)\sqrt x+\tfrac12+O_M(x^{-M})
 \qquad(M>0).
$$
Since $\xi(0)=1/2$, subtracting the convolution of $1+ce^{u/2}$ cancels both main terms. This calculation uses only the parity of the divisors and ordinary Poisson summation.

Write $V(u)=L(e^u)-1-ce^{u/2}$ for all real $u$. We have $|V(u)|\ll 1+e^u$. For $B=\tfrac12\log u$ the part of $(K*V)(u)$ from $|v|>B$ is $o(1)$, since $e^{2B}=u$ and $\pi/2>1$. If $|V|>1/2$ throughout $[u-B,u+B]$ then $V$ has constant sign there. It is continuous between jumps and each jump has size one. A change of sign between magnitudes above $1/2$ would require a larger jump. The integral over $[-B,B]$ would then have modulus at least $\tfrac12\int_{-B}^B K\to1/4$, contradicting $(K*V)(u)=O_M(e^{-Mu})$.

For large $X$ take $u$ satisfying $u-\tfrac12\log u=\log(\lceil X\rceil+1)$. The interval for $e^{u\pm B}$ has endpoints $\lceil X\rceil+1$ and $(\lceil X\rceil+1)u\le2X\log X$. At a point in that interval where $|V|\le1/2$, taking the integer part preserves $L$ and changes the square root by $O(X^{-1/2})$. This proves the assertion.

One can also measure excursions to **both** sides of this bias. For every fixed zero $\rho$ with $\delta=\Re\rho-1/2\ge0$, put $T(u)=e^{-u/2}(L(e^u)-1)-c$ on $u\ge0$ and zero elsewhere. Then each sign satisfies
$$
 \int_X^{2X\log X}[T(\log x)]_\pm\,\frac{dx}{x}\gg_\rho X^\delta
 \qquad\text{for all sufficiently large }X ,
$$
where $[a]_\pm=\max(\pm a,0)$. In particular even a known critical-line zero gives a fixed amount of each sign's mass in every interval. The centering by $c$ matters here.

For the proof take $k(v)=e^{-v/2}K(v)$, $\tau=\rho-1/2$, and the first primitive $k_1$ in the [prime oscillation argument](prime_sum_positivity.md#a-one-sided-integral-over-a-finite-interval-of-ordinary-primes). It satisfies $k_1'-\tau k_1=k$ and $|k_1|\ll_\rho k$. The Poisson identity above gives $(k*T)(u)=O_M(e^{-Mu})$ as $u\to+\infty$. Cutting $T$ off at $0$ costs a double-exponential tail there. At $-\infty$ the convolution also decays double-exponentially. Its entire bilateral Laplace transform at $z$, with $s=z+1/2$, is the continuation of
$$
 \tfrac12(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(2s)
     -\xi(s)\left(\frac1s+\frac c{s-1/2}\right).
$$
This follows from the absolutely convergent transform of $L$ for $\Re s>1$. At $z=\tau$ the value is $A=\tfrac12(\rho-1)\pi^{-\rho/2}\Gamma(\rho/2)\zeta(2\rho)\ne0$. For $\delta>0$ the last factor is in its Euler half-plane. For $\delta=0$ use ordinary [nonvanishing on the line of real part one](local_prime_matrix.md#cancellation-in-each-quadratic-form) and $\Im\rho\ne0$. Integrating $(k_1*T)'-\tau(k_1*T)=k*T$ from $-\infty$ now gives $(k_1*T)(u)=Ae^{\tau u}+O_M(e^{-Mu})$. Hence $k*|T|\gg_\rho e^{\delta u}$ and $k*T=o(1)$. The same tail estimate and choice of endpoints as above give the asserted lower bound for each sign.

## A mean square that retains off-line zeros

Put $\ell=\log2$. Let $b$ be the [compact density in the prime-sum construction](prime_sum_positivity.md#choosing-a-window-that-detects-every-zero) and set $w(v)=b'(v-\ell)$. It is supported on $[0,2\ell]$ and has integral zero. Its bilateral transform
$$
 W(z)=\int w(v)e^{zv}\,dv
   =-z\,2^z\prod_{j\ge1}\frac{\sinh(a_jz)}{a_jz},
 \qquad a_j=\frac{6\log2}{\pi^2j^2},
$$
has no zeros in $\Re z>0$. Define
$$
 F(x)=\sum_n\frac{\lambda(n)}{\sqrt n}w(\log(n/x)),\qquad
 E(X)=\int_0^X F(x)^2\,\frac{dx}{x}.
$$
Both quantities use finite sums for finite $X$. For $\Re z>1/2$, integrating each summand gives
$$
 \int_0^\infty F(x)x^{-z}\,\frac{dx}{x}
 =W(z)\frac{\zeta(1+2z)}{\zeta(1/2+z)} .
$$
A zero $\rho=\beta+i\gamma$ with $\beta>1/2$ gives a pole at $\tau=\rho-1/2$, since $W(\tau)\ne0$ and $\zeta(2\rho)\ne0$. There is a quantitative local consequence. With $\delta=\beta-1/2$, each sign has
$$
 \int_X^{2X\log X}[F(x)]_\pm\,\frac{dx}{x}\gg_\rho X^\delta,
 \qquad E(Y)\gg_\rho Y^{2\delta}(\log Y)^{-\delta}
 \quad\text{for every sufficiently large }X,Y.
$$
In particular a subpower upper bound for either one-sided integral along any unbounded sequence would establish [positivity in every fixed cone](prime_moment_operator.md#positivity-on-cones-suffices).

Indeed put $f(u)=F(e^u)$. Integration by parts in the step function $L$ gives $f=\phi*T_{\rm raw}$ with $T_{\rm raw}(u)=e^{-u/2}L(e^u)$ and $\phi(v)=w(-v)/2-w'(-v)$. The compact kernel $\phi$ annihilates the functions $1$ and $e^{-u/2}$ by the zero integral of $w$ and integration by parts. Thus $k*f$ decays faster than any exponential at both ends by the preceding Poisson estimate. Its entire transform at $z=\tau$ equals
$$
 W(\tau)\,\tfrac12\rho(\rho-1)\pi^{-\rho/2}\Gamma(\rho/2)\zeta(2\rho)\ne0 .
$$
The same differential equation yields $k*|f|\gg_\rho e^{\delta u}$ and the same lower bound for each sign. Outside $|v|\le B=\tfrac12\log u$ the convolution loses $o(1)$ by $|f(u)|\ll e^{u/2}$ on its support. This gives the one-sided integral estimate as before. Cauchy–Schwarz with weight $k$ on $[-B,B]$ also gives $\int_{u-B}^{u+B}|f(v)|^2\,dv\gg_\rho e^{2\delta u}$ since $k$ is bounded and integrable. Choose $e^{u+B}=Y$, so $e^u=Y/\sqrt u$ and $u\sim\log Y$. This proves the energy estimate.

In fact the growth exponent of $E(Y)$ is an ordinary limit equal to $2\Delta$, with $\Delta=\sup_\rho|\Re\rho-1/2|$. The lower bound just proved suffices, including the case $\Delta=0$ if the logarithm is taken as $\log(1+E)$. For the upper bound take any fixed $1/2+\Delta<\sigma<1$. On $\Re s\ge\sigma$ and in bounded vertical strips, $1/\zeta(s)$ grows at most polynomially in $|\Im s|$. Indeed at large heights $t$ take a disk centered at $2+it$ with left edge strictly between $1/2+\Delta$ and $\sigma$. Its branch of $\log\zeta$ is bounded at the center by Euler convergence. Its real part is $O(\log |t|)$ on the disk by the ordinary polynomial strip bound. Borel–Carathéodory on a slightly smaller disk gives the same bound for the absolute value along the segment from $\sigma+it$ to $2+it$. Mellin inversion for $F$ can therefore move to $\Re z=\sigma-1/2$, using the rapid vertical decay of $W$. This gives $F(x)\ll_\sigma x^{\sigma-1/2}$. Let $\sigma$ decrease to $1/2+\Delta$. If $\Delta=1/2$, the elementary bound $|F(x)|\ll\sqrt x$ suffices. The same upper estimate gives exponent $\Delta$ for each one-sided local integral, again using $\log(1+\cdot)$.

## Cancellation by squarefree kernel

Let $\operatorname{sf}(n)=\prod_{v_p(n)\ {\rm odd}}p$. In the double sum for $E(X)$ group each ordered pair $(m,n)$ by $k=\operatorname{sf}(mn)$. Write $E_k(X)$ for that group's signed contribution. Two quantitative estimates hold for $U=\log(4X)\ge1$:
$$
 \sum_{k\le K}|E_k(X)|\ll U\sqrt K,\qquad
 0\le \sum_{P^+(k)\le U^2}E_k(X)
       \le \sum_{P^+(k)\le U^2}|E_k(X)|
       \ll U\exp\!\left(O\!\left(\frac U{\log(2+U)}\right)\right).
 \tag{1}
$$
Here $P^+(1)=1$ and $P^+(k)$ otherwise denotes the largest prime factor. The second collection of pairs already satisfies the required subpower bound. It includes arbitrarily large products $mn$ whose large primes have matching exponent parity in $m$ and $n$.

To prove the estimates set
$$
 H(y)=\sum_{r\ge1}r^{-1}w(\log(yr^2)).
$$
It vanishes for $y\ge4$. On $0<y\le4$ comparison with the integral gives $|H(y)|\ll\sqrt y$, since $w$ has bounded variation and zero integral. A sharper Poisson estimate is given below. For $k$ squarefree write $\operatorname{sf}(m)=da$, $\operatorname{sf}(n)=db$, with $ab=k$, $d$ squarefree and $(d,k)=1$. At scale $x$ this gives the contribution
$$
 \frac{\lambda(k)}{\sqrt k}\sum_{ab=k}
 \sum_{\substack{d\ {\rm squarefree}\\(d,k)=1}}
              \frac{H(da/x)H(db/x)}{d}.
$$
For each split only $d\le4x/\max(a,b)$ occur. After the $1/\sqrt k$ factor each summand is $O(1/x)$. Integration from $x=1/4$, below which $F$ vanishes, therefore gives $|E_k(X)|\ll U\sum_{ab=k}1/\max(a,b)$. Summing over $ab\le K$, with the larger factor in the denominator, costs $O(\sqrt K)$ by the harmonic sum estimate. Alternatively the sum for one $k$ is at most $2^{\omega(k)}/\sqrt k$. Summing over squarefree $k$ supported on primes $p\le U^2$ gives the product $\prod_{p\le U^2}(1+2/\sqrt p)$. Chebyshev's upper bound for primes and partial summation give (1). Nonnegativity holds because equality of the parity patterns outside those primes is an equivalence relation on integers. Each class contributes the square of its own signed sum at each $x$.

There is a stronger cancellation in the individual sum $F(x)$. Write $n=dr^2$ with $d$ squarefree. This whole class contributes $\mu(d)H(d/x)/\sqrt d$. In the definition of $H(y)$ put $R=y^{-1/2}$ and $f(v)=w(2\log v)/v$ for $v>0$, extended by zero. Then $H(y)=R^{-1}\sum_{r\in\mathbb Z} f(r/R)$ and $\int f=0$. The compact kernel satisfies $\|f^{(j)}\|_\infty\le C^{j+1}(j!)^2$ by the derivative bound for $b$. Poisson summation and the resulting Fourier bound $|\widehat f(\xi)|\ll e^{-c\sqrt{|\xi|}}$ give $|H(y)|\ll e^{-c y^{-1/4}}$ on $0<y\le1$. For each $B>0$ first choose $C_B$ sufficiently large. Then
$$
 \sum_{\substack{d\le x/(C_B\log x)^4\\d\ {\rm squarefree}}}
     \frac{|H(d/x)|}{\sqrt d}\ll_B x^{-B}.
$$
Furthermore each nonempty class costs $O(x^{-1/2})$ by $|H(y)|\ll\sqrt y$. The classes with $P^+(d)\le(\log x)^2$ have combined cost $x^{o(1)}$. Indeed for each fixed $\sigma>1/2$ the number of such $d\le4x$ is at most $(4x)^\sigma\prod_{p\le(\log x)^2}(1+p^{-\sigma})=x^{\sigma+o(1)}$. Let $\sigma$ decrease to $1/2$. Thus in $F(x)$ itself the desired subpower estimate already holds for the union of these two sets of squarefree kernels. The remaining terms have both a small square part and a large prime occurring to odd order. Since the positive and negative part maps are 1-Lipschitz, the same deletions preserve the one-sided integral test at subpower accuracy.

## Which separations remain

For **coprime pairs** a lower bound for the upper growth exponent follows by removing common divisors. Define $E^*(X)$ by retaining only $(m,n)=1$ in the expansion of $E(X)$. Complete multiplicativity and $\lambda(d)^2=1$ give the exact decompositions
$$
 E(X)=\sum_{d\le4X}\frac1d E^*(X/d),\qquad
 E^*(X)=\sum_{d\le4X}\frac{\mu(d)}d E(X/d).
$$
If $E^*(X)$ were bounded above by $O(X^b)$ with $b>0$, the first identity would give the same upper bound for $E$. Thus a right-side zero forces a limsup exponent at least $2\beta-1$ for the **positive part** of $E^*$. The inversion also holds separately for each $k$, since $\operatorname{sf}(d^2mn)=\operatorname{sf}(mn)$. Consequently the absolute bounds in (1) continue to hold for primitive pairs with an extra factor $O(U)$.

For each fixed positive integer shift $h$, the primitive contribution from $n=m+h$ is $o(\log X)$. Its overlap integral, summed over $m$, is
$$
 \left(\int_{\mathbb R}w(v)^2\,dv\right)\sum_{\substack{m\le X\\(m,h)=1}}\frac{\lambda(m)\lambda(m+h)}m+O_h(1).
$$
Indeed a shift by $\log(1+h/m)$ changes the overlap of the translated windows by $O_h(1/m)$, and the endpoint range $X<m\le4X$ costs $O_h(1)$. To impose coprimality insert $\sum_{d\mid(m,h)}\mu(d)$. Complete multiplicativity then reduces the inner sums to the logarithmic two-point theorem at the finitely many fixed shifts $h/d$. The only primitive diagonal pair is $(1,1)$. [Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point correlations*](https://arxiv.org/abs/1509.05422)

More quantitatively, suppose $\beta>1/2$, put $b=2\beta-1$, and fix $0<\eta<b$. In the primitive energy retain only pairs satisfying all three inequalities
$$
 |m-n|>X^{b-\eta},\qquad
 \operatorname{sf}(mn)>X^{2(b-\eta)},\qquad
 P^+(\operatorname{sf}(mn))>(\log(4X))^2 .
$$
The positive part of this remaining signed sum still has limsup exponent at least $b$. First discard the union of the two excluded sets of squarefree kernels, using the absolute class bounds. Then discard small shifts among the remaining pairs. Even on an arbitrary subset the total absolute weight of $|m-n|\le H$ is $O((1+H)\log(4X))$, by summing $1/\sqrt{mn}$ for $m,n\le4X$ and using the bounded overlap length. All discarded terms have upper exponent strictly below $b$. For the full energy before imposing coprimality, the same bounds discard these three complements at every sufficiently large scale, by the lower bound for $E(X)$ above. The fixed-shift theorem and the square cancellations thus control specified parts of the arithmetic sum. An upper bound on the signed contribution from pairs in the displayed range remains open.
