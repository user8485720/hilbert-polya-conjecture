# Detecting off-line zeros with a local prime matrix

A scalar Gaussian at a single frequency can miss a pair because of its phase. The differences between neighboring Gaussian scales give a real symmetric matrix. A critical-line zero contributes a positive semidefinite matrix. An off-line zero forces a negative eigenvalue at a nearby grid point, even in the presence of larger positive contributions.

For $s>0$ use the pole and archimedean terms
$$
 B_s(t)=2\sqrt{\pi s}\,e^{s(1/4-t^2)}\cos(st),\qquad
 G_s(t)=\frac1{2\pi}\int_{\mathbb R}e^{-s(v-t)^2}
       \big[\Re\psi_\Gamma(1/4+iv/2)-\log\pi\big]\,dv ,
$$
where $\psi_\Gamma=\Gamma'/\Gamma$. Write a nontrivial zero as $\rho=1/2+\delta+i\gamma$. The [Gaussian explicit formula](gaussian_prime_pairs.md#proof-of-the-growth-formula) expresses $\sum_\rho e^{-s(t-\gamma+i\delta)^2}$ in terms of these two functions and an absolutely convergent sum over prime powers. All zero sums count multiplicities.

Fix $t\ge1$, let $m=\lceil10+2\log(2+t)\rceil$ and $h=1/(2m)$. For integer $n\ge1$ use the same cutoff $R_n=\exp(3(n+1))$ at all scales $s\in[n,n+1]$. Define
$$
 C_{n,s}(t)=G_s(t)+\frac{B_s(t)-
   \sum_{2\le d\le R_n}\Lambda(d)d^{-1/2}
    e^{-(\log d)^2/(4s)}\cos(t\log d)}{\sqrt{\pi s}},
 \qquad
 J_n(t)_{ij}= C_{n,n+(i+j)h}(t)-C_{n,n+(i+j+1)h}(t),
 \quad 0\le i,j<m .
$$
The matrix takes $2m$ scalar evaluations using only ordinary prime powers and these completion terms. Its dimension depends on the grid point alone.

**Theorem.** With $x_+=\max(x,0)$,
$$
 \lim_{n\to\infty}\frac1n\log\!\left(e^{-n/4}+[-\lambda_{\min}J_n(t)]_+\right)
 =\max\!\left\{-\tfrac14,\
       \sup_{\rho:\,\delta\ne0}\big[\delta^2-(\gamma-t)^2\big]\right\}. \tag{1}
$$
The supremum over an empty set is $-\infty$. The rate measures only off-line zeros. In particular the full untwisted positivity condition is equivalent to the following arithmetic inequality on the half-integer grid.
$$
 \text{For each }t=1,\tfrac32,2,\ldots,\quad
 J_n(t)\succeq-e^{-n/8}I_m\quad\text{for infinitely many integers }n . \tag{2}
$$
The successful scales may depend on $t$. Each off-line zero at positive height has a grid point within $1/4$, since the first zeros lie above height one. There the rate in (1) is at least $\delta^2-1/16>-1/8$, and (2) fails at every sufficiently large scale. Conversely, if all zeros are on the line, the left side of (1) is $-1/4$. For a cone of slope $C$, put $U=\max(3\cdot10^{12},\sqrt{wC}+8)$ with $w=961/4$. Condition (2) through grid height $U+1$ excludes every off-line zero through $U$ by the nearest-grid-point argument, so the [finite-height theorem](prime_positivity_region.md#what-a-verified-finite-height-gives-at-all-degrees) proves strict positivity at every degree of that cone. The existing Euler certificate gives the matrix bound in (2) throughout $1\le t\le116$ because every possible off-line ordinate is above $117.5$ in absolute value. At general grid points the required lower bound remains unproved. [Finite Euler certificate](untwisted_cone.md#bounding-all-the-unobserved-off-line-contributions) · [Moment positivity and the operator](prime_moment_operator.md#2-the-exact-positivity-condition)

## Proof of the eigenvalue formula

For each zero put $z_\rho=\gamma-i\delta$ and write $a_\rho=-(t-z_\rho)^2$ and $q_\rho=e^{ha_\rho}$. Replacing $C_{n,s}$ by $K_s(t)=\sum_\rho e^{s a_\rho}$ costs at most $12\sqrt n\,e^{-3n/4}$ per evaluation. Indeed, in the omitted sum group $\log d$ in bins $[3s+l,3s+l+1)$ and use $\Lambda(d)\le\log d$. After division by $\sqrt{\pi s}$ the resulting bound is
$$
 \frac{e^{1-3s/4}}{\sqrt{\pi s}}
       \sum_{l\ge0}(3s+l+1)e^{-l}
 \le 12\sqrt{s}\,e^{-3s/4}\le12\sqrt n\,e^{-3n/4}.
$$
Thus the error in matrix operator norm is at most $24m\sqrt n\,e^{-3n/4}$. For the exact matrix, its quadratic form at a real coefficient vector $v$ is
$$
 \sum_\rho e^{n a_\rho}(1-q_\rho)P(q_\rho)^2,\qquad
 P(x)=\sum_{i=0}^{m-1}v_i x^i .
$$
When $\delta=0$, $a_\rho\le0$ and $0<q_\rho\le1$, so this contribution is nonnegative. This gives the upper bound on the growth of the negative part in (1). For $\|v\|_2=1$ the other factors multiplying $e^{n a_\rho}$ are bounded in terms of $m$, and $\sum_\rho e^{\Re a_\rho}$ converges by the zero count.

Only zeros with $|\gamma-t|<1/\sqrt2$ can have $\Re a_\rho>-1/4$. There are at most $m$ of them, including multiplicity. In fact the logarithmic derivative of the paired product of $\xi$ gives
$$
 \Re\frac{\xi'}{\xi}(2+it)
 =\sum_\rho\frac{2-\beta}{(2-\beta)^2+(t-\gamma)^2}.
$$
Every summand in this interval is at least $4/9$. The completion factors and the absolute Euler series at $2+it$ bound the left side by $4.25+\tfrac12\log(2+t)$. To check the constants, the two rational terms contribute at most $1.5$, and $\sum_{d\ge2}(\log d)/d^2<2$. The digamma series gives $\Re\psi_\Gamma(1+iy)=-\gamma_{\rm E}+\sum_{k\ge1}y^2/[k(k^2+y^2)]\le1.5+\log(2+|y|)$ by splitting at $\lceil1+|y|\rceil$. These bounds prove the dimension claim. [Euler derivatives and paired product](prime_moment_operator.md#1-moments-evaluated-from-prime-powers) · [Digamma series](https://dlmf.nist.gov/5.7.E6)

Suppose an off-line zero has $\Re a_\rho>-1/4$ and choose one attaining the largest such value. On this finite set $|\Im a_\rho|=2|\delta(t-\gamma)|<1/\sqrt2$. Thus equal $q_\rho$ have equal $a_\rho$ and their multiplicities add. For the chosen zero there are two cases.

* If $\gamma=t$, then $q_\rho>1$. Interpolate $P(q_\rho)=1$ and set $P=0$ at every other distinct node above the cutoff. The chosen contribution is negative.
* If $\gamma\ne t$, then $q_\rho$ is nonreal. Prescribe a unit value $P(q_\rho)$ whose square makes $e^{n a_\rho}(1-q_\rho)P(q_\rho)^2$ negative real. Prescribe its conjugate at $\overline{q_\rho}$ and zero at the other nodes above the cutoff. The pair contributes $-2|1-q_\rho|e^{n\Re a_\rho}$ times its multiplicity.

In each case ordinary polynomial interpolation gives real coefficients of degree at most $m-1$. Their norms are uniformly bounded in $n$ because the nodes are fixed and the prescribed values have modulus at most one. All remaining terms together cost $O_t(e^{-n/4})$. The Rayleigh quotient therefore gives $-\lambda_{\min}J_n(t)\gg_t e^{n\Re a_\rho}$ for every sufficiently large $n$. When no off-line exponent exceeds $-1/4$, the floor inside the logarithm supplies the lower bound. This proves (1). The arithmetic matrix can be evaluated without locating its interpolation nodes.

The same interpolation counts the negative eigenvalues. Fix $\theta>-1/4$ different from all the off-line exponents $\Re a_\rho$. Among the distinct nodes above $\theta$, count one for each nonreal conjugate pair and one for each real $q_\rho>1$. For sufficiently large $n$ this count equals the number of eigenvalues of $J_n(t)$ below $-e^{\theta n}$. For the lower bound interpolate at all nodes above $-1/4$ as before, now allowing an independent real amplitude in each selected negative direction. Their negative quadratic form dominates $e^{\theta n}$ times the squared norm uniformly on that subspace. For the upper bound, each complex conjugate block has one negative direction, since its form on a complex value $P(q)$ is $2\Re[b P(q)^2]$ with $b\ne0$. Each real $q>1$ block has one as well. Imposing the corresponding real linear constraints removes these negative directions. Critical-line nodes are positive semidefinite, and the off-line terms below $\theta$ have total norm $o_t(e^{\theta n})$. The min-max principle gives the upper count.

## How far the prime sum must extend

The Euler tail needed for (2) has a sharp exponential scale. Let $c>1$ and replace the common cutoff by $e^{cn}$. Write $f(c)=c/2-c^2/4$. For each fixed grid point the resulting matrix differs from the one built with *all* prime powers by $O_{c,t}(n^{-1/2}e^{nf(c)})$. Indeed Chebyshev's estimate $\psi(x)=\sum_{d\le x}\Lambda(d)\ll x$ bounds each unit log bin by its exponential mass, and above $u=cn$ the exponent $u/2-u^2/(4s)$ decreases at a rate bounded away from zero for $s\in[n,n+1]$, once $n$ is large. Its value at the endpoint is $nf(c)+O_c(1)$. In particular $c=1+\sqrt{3/2}$ already gives $o_t(e^{-n/8})$ in matrix norm and suffices in (2). Formula (1) uses the larger cutoff specified there.

For a common cutoff $e^{cn}$ the matrix error has logarithmic **limsup** rate exactly $f(c)$ at each fixed $t>0$. This can be seen directly from the omitted primes. Put $v=cn$, $s=n+l$ with $l=0$ or $h$, and $a=(c-1)/2$. The normalized tail at that scale equals
$$
 \frac{e^{nf(c)}}{\sqrt{\pi n}}
 \left[e^{c^2l/4}\Re\frac{e^{itcn}}{a-it}+o_{c,t}(1)\right].
$$
For a proof, translate $u=\log d$ by $v$. By the prime number theorem the measures $e^{-v}d\psi(e^{v+y})$ tend on compact $y\ge0$ to $e^y\,dy$. The translated kernel after extracting the displayed factor tends there to $e^{c^2l/4}e^{-(1+c)y/2}e^{ity}$. Chebyshev's bound gives a summable geometric majorant on unit bins, since $c>1$. Integrating $e^{-ay}e^{ity}$ gives $(a-it)^{-1}$. Along infinitely many integers $n$, $e^{itcn}\to1$, so the real part tends to $a/(a^2+t^2)>0$. Subtracting the two scales leaves the nonzero factor $1-e^{c^2h/4}$ in the first diagonal entry. This proves the lower limsup. For $1<c<1+\sqrt{3/2}$ the omitted tail thus exceeds the tolerance along a subsequence, so its signed contribution matters at that cutoff. The bound on the fully retained matrix in (2) is the unresolved arithmetic step. [Classical prime number theorem](https://people.maths.ox.ac.uk/greenbj/papers/primenumbers.pdf)

## Cancellation in each quadratic form

Fix a grid height $t\ge1$. For a real unit vector $v$, let $S_+$ and $S_-$ be the sums of the positive and negative parts of its prime-power summands, both taken as nonnegative magnitudes. **Each has exponential rate $1/4$, and $S_+/S_-=1+O_t(e^{-\kappa_t n})$ for some $\kappa_t>0$.** These bounds are uniform even when $v$ is chosen anew at each $n$.

To prove this, write $W_s(u)=e^{-u^2/(4s)}/\sqrt{\pi s}$ and let $g(u)$ be the linear combination of the differences $W_{n+(i+j)h}(u)-W_{n+(i+j+1)h}(u)$ with coefficients $v_i v_j$. The prime sum in question has summands $\Lambda(d)d^{-1/2}g(\log d)\cos(t\log d)$ for $d\le R_n$. Its continuous counterpart uses $e^{u/2}du$ for $u>0$. The bilateral transform is exactly
$$
 \int_{\mathbb R} e^{zu}g(u)\,du
     =2e^{nz^2}(1-e^{hz^2})P(e^{hz^2})^2 .
$$
At $z=1/2+it$ this bounds the signed continuous sum by $O_t(1)$, since the integral over $u<0$ is bounded. Its absolute integral on $u>0$ is at least $c_t n^{1-m}e^{n/4}$. For this lower bound multiply $g(u)\cos(tu)$ by $e^{u/2+i(t+b)u}$ and choose $b$ in $[0,n^{-1/2}]$. The transform at frequency $2t+b$ is exponentially smaller than $e^{n/4}$. At frequency $b$, the factor $1-e^{h(1/2+ib)^2}$ is bounded away from zero. At $m$ equally spaced $b$ in this interval the nodes $e^{h(1/2+ib)^2}$ are separated by $\gg_t n^{-1/2}$. Lagrange interpolation and $\|v\|_2=1$ imply that at least one node has $|P|\gg_t n^{-(m-1)/2}$. This gives the lower bound, again deducting the bounded contribution from $u<0$. The triangle inequality bounds the absolute integral above by $O_t(e^{n/4})$.

For the absolute sum, partial summation replaces the prime-power measure by its continuous counterpart at cost $O_t(e^{n/4-c_t\sqrt n})$. Indeed the classical prime number theorem saves $e^{-c\sqrt n}$ on $n/2\le u\le3n/2$. The kernel and its first derivative are bounded there by a fixed sum of Gaussians times a polynomial in $n$. Off this interval the identity $u/2-u^2/(4s)=s/4-(u-s)^2/(4s)$ saves $e^{-c'n}$ relative to $e^{n/4}$, uniformly for $n\le s\le n+1$. The absolute value is locally Lipschitz and obeys the same derivative bound almost everywhere. The cutoff at $R_n$ costs less by the preceding tail estimate. Thus $n^{1-m}e^{n/4}\ll_t S_++S_-\ll_t e^{n/4}$ for large $n$. [Johnston and Yang, prime number theorem with error term](https://arxiv.org/abs/2204.01980)

For the signed sum, a local contour shift saves an exponential factor at each fixed $t$. The needed zero-free neighborhood follows from the Euler product itself. For $\sigma>1$ and real $u\ne0$, taking real logarithms in the Euler product and using $3+4\cos\theta+\cos(2\theta)=2(1+\cos\theta)^2\ge0$ yields
$$
 \zeta(\sigma)^3|\zeta(\sigma+iu)|^4|\zeta(\sigma+2iu)|\ge1.
$$
If $\zeta(1+iu)=0$, the left side tends to zero as $\sigma\downarrow1$. The pole at $1$ has order one, and $\zeta$ is holomorphic at $1+2iu$. This proves nonvanishing on $\Re z=1$ away from the pole. The segment with imaginary part in $[t-3/4,t+3/4]$ avoids zero height. Compactness, together with absolute Euler convergence to the right, gives $0<\eta_t<1/4$ such that $-\zeta'/\zeta$ is holomorphic on a neighborhood of the closed rectangle
$$
 1-\eta_t\le\Re z\le 1/2+5/8,\qquad |\Im z-t|\le3/4 .
$$

Put $a_t=1/2-\eta_t$ and $b=5/8$. Gaussian inversion and absolute convergence on the starting line give
$$
 D_s(t)=\sum_{d\ge2}\Lambda(d)d^{-1/2-it}W_s(\log d)
     =\frac{1}{\pi i}\int_{b-i\infty}^{b+i\infty}
       -\frac{\zeta'}{\zeta}(1/2+it+z)e^{s z^2}\,dz .
$$
Move the segment $|\Im z|\le3/4$ to $\Re z=a_t$. On the shifted segment the logarithmic derivative is bounded in terms of $t$, and integration of $e^{-s(\Im z)^2}$ gives $O_t(s^{-1/2}e^{s a_t^2})$. Each horizontal connector costs $O_t(e^{-11s/64})$ since $b^2-(3/4)^2=-11/64$. On the two unshifted rays the absolutely convergent Euler series bounds the logarithmic derivative uniformly, and the Gaussian tails also cost $O(e^{-11s/64})$ for $s\ge1$.

Taking real parts and forming the differences defining $g$ gives $|S_+-S_-|\ll_t n^{-1/2}e^{n a_t^2}$. Here $\sum_{i,j}|v_iv_j|\le m$, all the scales lie in $[n,n+1]$, and the common cutoff error is $O_t(\sqrt n\,e^{-3n/4})$. Dividing by the absolute sum bounds the relative imbalance by $O_t(n^{m-3/2}e^{-(1/4-a_t^2)n})$. In particular one can take $\kappa_t=(1/4-a_t^2)/2$ in the stated ratio. At fixed $t$, the pole and archimedean terms in each evaluation are $O_t(n^{-1/2})$ by their defining formulas. This yields $\lambda_{\min}J_n(t)\ge -C_t n^{-1/2}e^{a_t^2n}$. The absolute error bound still grows with exponent $a_t^2>0$, while (2) requires a lower bound of $-e^{-n/8}$ along an unbounded sequence.
