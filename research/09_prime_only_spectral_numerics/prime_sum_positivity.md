# Positivity from the one-sided prime estimate

**Theorem.** Fix $w>1/4$. Let $b_n$ be the Euler-product moments of the completed Riemann zeta function at $s_0=1/2+\sqrt w$, and put
$$
d_{n,j}=\sum_{\ell=0}^{j}(-1)^\ell\binom j\ell b_{n+\ell}.
$$
The one-sided estimate for weighted prime sums and the auxiliary quadratic-twist theorem specified below imply $d_{n,j}\ge0$ for **every** $n,j\ge0$. In particular the conclusion holds for every fixed slope $C$ on $0\le j\le C(n+1)$, starting at $n=0$. In fact every difference is strictly positive.

The arithmetic inputs are from the Alpöge–Claude development in this repository. The argument below starts before its deduction of Dirichlet GRH. It transfers an estimate for signed prime sums to the value of each rational test that defines the operator's inner product. Zeta-zero locations are conclusions of the construction. The auxiliary twist theorem does use a zero-density estimate for a separate family. The transfer and its operator corollary are written proofs. [Moment definitions](prime_moment_operator.md#1-moments-evaluated-from-prime-powers) · [Arithmetic estimate](../../lean/src/New/Main.lean) · [Auxiliary twist theorem](../../lean/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean)

## 1. The arithmetic inputs

Take $M=18480$, $\phi=\varphi(M)$ and the invertible residue class $9239\bmod M$. These are the level and class used by the arithmetic development for zeta. For a prime $d$ in this class let $\chi_d$ be its quadratic character. Write
$$
a_d(m)=\mathbf1_{m\equiv1\bmod M}\Lambda(m)(1-\chi_d(m)),\qquad
R_d(x)=\sum_{m\le x}a_d(m)(1/m-1/x)-\frac{\log x}{\phi}-c_d.
$$
The Euler term here uses the von Mangoldt function $\Lambda$. The constant $c_d$ is the real part of the regularized logarithmic-derivative mean at $1$ in the definition of `primeError`. It removes the remaining pole at $1$ in the Mellin transform below.

* For every such $d$ and every $\beta>1/2$, $R_d(x)\le x^{\beta-1}$ for all sufficiently large $x$. Choose $0<\varepsilon<1/100$ with $1/2+8\varepsilon<\beta$ in `eventually_primeError_le_rpow`. The threshold can depend on both $d$ and $\beta$.
* For each $\beta>1/2$ and finite $U$, `exists_entireL_quadTwist_ne_zero` supplies one such $d$ for which **all** the factors belonging to $\chi\chi_d$, $\chi\bmod M$, are nonzero in $\Re s\ge\beta$, $|\Im s|\le U$. Passing to the inducing primitive character preserves zeros in the open strip. The removed finite Euler factors have zeros only on $\Re s=0$.

The order of selection matters. A compact set of test parameters will determine $\beta,U$. The twist theorem then selects $d$, and only that fixed $d$ is used in the prime estimate. [Definitions and Mellin transform](../../lean/src/New/Endgame/PrimeError.lean) · [Choice of arithmetic parameters](../../lean/src/New/Main.lean) · [Twist selection and zero density](../../lean/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean)

## 2. An integrable prime remainder

Choose $1/2<\beta<1$ and a twist as above, including height zero in its rectangle. Then
$$
\int_1^\infty |R_d(x)|x^{-\sigma}\,dx<\infty\qquad(\sigma>\beta). \tag{1}
$$
This is the point where a one-sided estimate suffices for a signed Fourier integral.

Indeed, for $\Re s>1$ direct integration gives
$$
\Phi(s)=\int_1^\infty R_d(x)x^{-s}\,dx
=\frac{\sum_m a_d(m)m^{-s}}{s(s-1)}
 -\frac{1}{\phi(s-1)^2}-\frac{c_d}{s-1}.
$$
Character orthogonality expresses the numerator as the average of $-L'/L(s,\chi)+L'/L(s,\chi\chi_d)$. Hence $\Phi$ continues meromorphically, is regular at $1$, and has at most simple poles on $(\beta,1)$. Its residue at real $v$ in this interval is
$$
\frac{\sum_{\chi\bmod M}(\operatorname{ord}_v L(s,\chi)-
                 \operatorname{ord}_v L(s,\chi\chi_d))}{\phi\,v(1-v)}\ge0 .
$$
The inequality uses only the selected twist at height zero and nonnegative orders of holomorphic factors. For real $v>1$ the original Euler series converges.

Enlarge $K$ so that $B(x)=Kx^{\beta-1}-R_d(x)\ge0$ on $[1,\infty)$. Its Mellin integral agrees with $K/(s-\beta)-\Phi(s)$ on $\Re s>1$. If the abscissa of convergence were $\alpha>\beta$, Landau's theorem for a nonnegative Laplace integral (use $x=e^u$) would give a singularity at the real point $\alpha$. The continuation has there at most a simple pole of nonpositive residue. A strictly negative residue would make the integral negative as real $s\downarrow\alpha$, and a zero residue makes the singularity removable. Thus the integral converges for real $\sigma>\beta$. Now $|R_d|\le B+Kx^{\beta-1}$ gives (1). This argument requires no sign or vanishing assertion at a nonreal pole of the untwisted factors. [Polar transform in the arithmetic source](../../lean/src/New/Endgame/PrimeError.lean) · [Landau argument for nonnegative Laplace measures](../../lean/src/Lib/Analytic/Landau/PolarLandau.lean)

## 3. A test for a negative contribution

Fix $p=n+1\ge1$ and $j\ge0$ once and for all. With the spectral variable $t=(s-1/2)/i$, put
$$
y(t)=\frac{w}{w+t^2},\qquad h(t)=y(t)^p(1-y(t))^j,\qquad
H_\lambda(t)=\frac{h(t)^2}{\lambda-h(t)} .
$$
For real $t$, $0\le h(t)\le1$. We will show that the untwisted family resolvent has no pole in $\Re\lambda<0$. This is a test of the sign of the contribution to this particular moment difference. It applies even when the arguments at which the explicit formula evaluates $h$ could be complex.

For a finite family $\mathcal F$ of primitive characters, with repetitions retained, write
$$
S_{\mathcal F}(\lambda)=\sum_{\chi\in\mathcal F}\sum_{\rho_\chi}
             \frac{h(t_{\rho_\chi})^2}{\lambda-h(t_{\rho_\chi})},
\qquad t_\rho=(\rho-1/2)/i.
$$
The inner sum is over all nontrivial zeros with analytic multiplicity. All $|\Im t_\rho|\le1/2$, $h(t)=O(|\Re t|^{-2p})$ uniformly in this strip, and the zero count is $O_\chi(T\log(2+T))$. Thus the sum is meromorphic off $\lambda=0$ with locally normally convergent tails. At any attained nonzero value $\lambda_0=h(t_\rho)$ the residue is exactly $m\lambda_0^2$, where $m$ counts **all** occurrences. In particular coincident test values cannot cancel, including across distinct characters.

Let $\mathcal U$ contain the primitive characters inducing the characters modulo $M$, and $\mathcal V_d$ those inducing their twists by $\chi_d$. We next continue $S_{\mathcal U}-S_{\mathcal V_d}$ by its prime formula.

## 4. Cancellation of the pole term in the prime formula

Write $f_\lambda(u)=\int_{\mathbb R}H_\lambda(t)e^{-itu}\,dt$, $g_\lambda(x)=x^{-1/2}f_\lambda(\log x)$, and $A(x)=\sum_{m\le x}a_d(m)$. Start near a sufficiently large negative real $\lambda$. Fix $1/2<d_0<\sqrt w$. Boundedness of $h$ on $|\Im t|\le d_0$ ensures that $H_\lambda$ is analytic there for these starting parameters. It decays like $O((1+|t|)^{-4p})$ along the strip. The ordinary even-test explicit formula gives
$$
S_{\mathcal U}-S_{\mathcal V_d}=\mathcal A(\lambda)+\mathcal E(\lambda)
       +2H_\lambda(i/2)-\frac{\phi}{\pi}\int_1^\infty g_\lambda\,dA. \tag{2}
$$
Here $\mathcal A$ is the difference of the gamma and conductor integrals. Each is $(2\pi)^{-1}\int_{\mathbb R}H_\lambda(t)[\log(q/\pi)+\Re\psi((1/2+\mathfrak a+it)/2)]\,dt$ for primitive conductor $q$ and parity $\mathfrak a$. The two pole evaluations come from the single principal member of $\mathcal U$. Character orthogonality gives the factor $\phi$ in the prime sum, and evenness combines the two Fourier signs. The correction $\mathcal E$ accounts for using primitive completions with prime coefficients taken at the original levels. It is a finite sum over primes dividing $Md$ of series over their powers, with coefficients bounded by $O_{M,d}((\log q_0)q_0^{-k/2})$ multiplying $f_\lambda(k\log q_0)$ for prime $q_0$. These corrections converge normally even after the strip narrows. Formula (2) follows by integrating the completed logarithmic derivatives on the two sides of the critical strip. The decay of this rational test also allows the explicit formula for rapidly decreasing tests to be applied first to $H_\lambda(t)e^{-\epsilon t^2}$ and then by dominated convergence as $\epsilon\downarrow0$. [Explicit-formula conventions](../00_shared_spec/CONVENTIONS.md) · [Weil formula for Dirichlet characters](https://sites.unimi.it/molteni/research/papers-pdf/Explicit%20formulae%20for%20L-functions%20and%20generators%20of%20the%20class%20group.pdf)

The continuous main term $dx/\phi$ cancels the dangerous evaluation of $H_\lambda$ away from the real axis. Fourier inversion and evenness give
$$
2H_\lambda(i/2)-\frac1\pi\int_1^\infty g_\lambda(x)\,dx
=\frac1\pi\int_0^\infty e^{-u/2} f_\lambda(u)\,du . \tag{3}
$$
For the remaining signed measure, $x^2R_d'(x)=A(x)-x/\phi$ almost everywhere. Two integrations by parts give
$$
\int_1^\infty g_\lambda(dA-dx/\phi)
=\frac{g_\lambda(1)}{\phi}+R_d(1)g_\lambda'(1)
 +\int_1^\infty R_d(x)x^{-1/2}
       [f_\lambda''(\log x)-f_\lambda(\log x)/4]\,dx. \tag{4}
$$
The endpoint terms use $A(1)=0$. At infinity the boundary terms vanish in the starting strip by the elementary bounds $A(x)=O(x\log x)$, $R_d(x)=O(1+\log^2 x)$ and Fourier decay $O(x^{-d_0})$ in the logarithmic variable. Equations (3) and (4) keep the cancellation that would be lost on taking absolute values of the individual prime-power contributions.

## 5. Continuation and positivity

Join a given $\lambda_0$ in the open left half-plane to the starting parameter by a bounded connected open set whose closure stays in that half-plane. For some $\eta>0$, $H_\lambda(t)$ is holomorphic in $|\Im t|\le\eta$ uniformly on this closure. Indeed $h$ is real nonnegative on the real axis, and tends uniformly to zero at large $|\Re t|$ in any narrower strip than its poles. Compactness handles the remaining $t$. Reduce $\eta$ if necessary to have $0<\eta<1/2$ and retain a neighborhood of the closure for holomorphic dependence on $\lambda$.

On the lines $\Im t=\pm\eta$, the functions $t^k H_\lambda(t)$, $0\le k\le2$, have uniformly bounded integrals of their absolute values. The contour shift thus gives
$$
|f_\lambda^{(k)}(u)|\le C e^{-\eta u}\quad (u\ge0,\ 0\le k\le2). \tag{5}
$$
Choose $\beta$ strictly between $1/2$ and $1/2+\eta$. Choose finite $U$ so large that $|h(t)|<\tfrac12\min|\lambda|$ for $|\Re t|>U$, $|\Im t|\le1/2$, on the chosen parameter set. Select $d$ using §1. By (1) at $\sigma=1/2+\eta$, (5) is an integrable majorant in (4). Equations (2)–(4) now continue the difference holomorphically across the chosen set. In this continuation (3) is used as a whole, including parameters where the original terms in its left side are individually singular.

The twisted sum $S_{\mathcal V_d}$ itself is holomorphic there. For $|\Re t_\rho|\le U$, twist selection and the functional equation give $|\Im t_\rho|<\beta-1/2<\eta$. The twisted family is closed under conjugating the character. For $|\Re t_\rho|>U$, the bound defining $U$ separates the denominators from zero and yields a normally convergent tail. Adding the twisted sum continues $S_{\mathcal U}$ holomorphically. Its meromorphic zero-sum expression agrees near the starting parameter and hence throughout by uniqueness. A negative-real-part value $h(t_\rho)=\lambda_0$ for any untwisted member would give the nonzero residue in §3. Therefore $\Re h(t_\rho)\ge0$ for each untwisted contribution to this test.

For zeta, write $F(v)=\xi(1/2+\sqrt v)$. Its genus-zero product gives $F'(v)/F(v)=\sum_u m_u/(v-u)$ over its distinct zeros. Each $u=(\rho-1/2)^2$ has two preimages with equal order by the functional equation, and $F(0)>0$ by the alternating eta series. Differentiating at the Euler point and taking the finite difference therefore gives
$$
2w\,d_{p-1,j}=\sum_{\rho\ {\rm of}\ \zeta} h(t_\rho)
             =\sum_{\rho\ {\rm of}\ \zeta}\Re h(t_\rho)\ge0.
$$
The sum is absolutely convergent, and reflection makes it real. This gives every moment inequality. The choice of twist was local to the test parameter. Strictness follows from the support of the representing measure below.

## 6. From the positive form to the determinant

The preceding inequalities produce a positive measure on $[0,1]$ with moments $b_n$. Rescale to $x=y/w$, retaining its mass, and call the measure $\nu$. Its transform satisfies
$$
\frac{F'(w+z)}{F(w+z)}=\int\frac{d\nu(x)}{1+zx},\qquad F(v)=\xi(1/2+\sqrt v),
$$
first by the Euler Taylor series near $z=0$. The transform is meromorphic by the left side. Equivalently, the ordinary Cauchy transform is $\int d\nu(x)/(\zeta-x)=F'(w-1/\zeta)/[\zeta F(w-1/\zeta)]$ for nonreal $\zeta$, by continuation. Stieltjes inversion on compact subintervals of $(0,1/w]$ shows that $\nu$ has only atoms there. Indeed on intervals away from poles the boundary values extend holomorphically and are real, so the inversion integral vanishes. An atom at $x>0$ gives a pole in $z$ of residue $\nu(\{x\})/x$, a positive integer because it is an order of the entire function $F$. There is no atom at $0$, since the transform tends to zero as $z\to+\infty$ by Stirling's formula and Euler convergence. There is a gap below the endpoint $1/w$ since $F(0)>0$. The measure is nonzero because $F$ is nonconstant by its real-axis growth. It therefore has positive mass in $(0,1/w)$, where $(wx)^n(1-wx)^j$ is strictly positive. This proves strictness at every Euler point. Thus the atomic masses have exactly the integer weights required by the trace subtraction in the [Jacobi construction](prime_moment_operator.md#3-cyclic-jacobi-matrices-and-recovery-of-multiplicities).

For the resulting positive trace-class operator $J$, $\operatorname{Tr}J^k=p_k(w)$. Consequently $\det(I+zJ)=F(w+z)/F(w)$ by the trace series near zero and continuation of both entire functions. With $A=(J^{-1}-wI)^{1/2}$ on its spectral-calculus domain, this gives
$$
\det(I-t^2 A^{-2})=\frac{\xi(1/2+it)}{\xi(1/2)} .
$$
Self-adjointness of $A\oplus(-A)$ and this identity force the nontrivial zeros onto the critical line, with their analytic multiplicities. The arithmetic burden is the one-sided estimate and selection of the auxiliary twist. This is a spectral deduction from those inputs. A proof of the moment signs using the untwisted zeta prime sum alone would remove that dependence.

## The untwisted prime sum

There is a version of the proof using only $\Lambda(m)$ for zeta. Its sufficient arithmetic hypothesis is an eventual one-sided bound
$$
R_0(x)=\sum_{m\le x}\Lambda(m)(1/m-1/x)-\log x+1+\gamma_{\rm E}
 \ \le K_\epsilon x^{-1/2+\epsilon}\qquad(\epsilon>0).
$$
The constant follows from the Laurent expansion of $-\zeta'/\zeta$ at $1$. Section 2 works for $R_0$ because the alternating eta series excludes real zeta zeros in $(1/2,1)$. Equations (2)–(5) then apply with a single zeta member, no twisted family and $\phi=1$. The weighted estimate in §1 does not itself assert this bound for $R_0$. An independent proof of the latter from the untwisted sum remains a separate question.

**How strong is the untwisted bound?** It is equivalent to RH. In fact there is an exact envelope with a specified constant. Set
$$
E(x)=\sqrt{x}\,R_0(x)-\frac1{\sqrt{x}}\left(\log(2\pi)-
                \sum_{k\ge1}\frac{x^{-2k}}{2k(2k+1)}\right).
$$
Then RH is equivalent to $E(x)\le E(1)=2+\gamma_{\rm E}-\log(4\pi)$ for every real $x\ge1$.

To see the forward implication, the ordinary integrated explicit formula gives
$$
E(x)=\sum_{\rho}\frac{x^{\rho-1/2}}{\rho(1-\rho)}
$$
with multiplicity. Indeed the Mellin integrand for $\sum_{n\le x}\Lambda(n)(x/n-1)$ is $-(\zeta'/\zeta)(s)x^s/[s(s-1)]$ on a line to the right of $1$. Its double pole at $1$ gives $x\log x-(1+\gamma_{\rm E})x$, its pole at $0$ gives $\log(2\pi)$, and the trivial zeros give the displayed series. The standard Mellin contour shift is valid for $x>1$ with the extra integration factor. The zero sum converges absolutely by the zero count, and continuity gives $x=1$, since $\sum_{k\ge1}1/[2k(2k+1)]=1-\log2$. On RH the terms are phases with positive coefficients $1/(1/4+(\Im\rho)^2)$. Taking real parts proves the sharp upper bound. Conversely, the envelope gives $R_0(x)\ll x^{-1/2}$ on the upper side. The untwisted Landau argument above continues $\int_1^\infty R_0(x)x^{-s}dx$ holomorphically to $\Re s>1/2$. A zeta zero there would have nonzero residue in that transform. Reflection gives RH. Thus assuming even the earlier one-sided $x^{-1/2+\epsilon}$ estimate for every $\epsilon$ would already assume an equivalent statement. [Classical explicit formula and Mellin contour, Chapter 7](https://people.maths.ox.ac.uk/greenbj/papers/primenumbers.pdf)

An elementary divisor identity illustrates why the smoothing by itself does not give this envelope. Put $P(x)=xR_0(x)$ for $x\ge1$, $H_X=\sum_{n\le X}1/n$, $L_X=\sum_{n\le X}(\log n)/n$ and $X=\lfloor x\rfloor$. Since $\sum_{d\mid n}\Lambda(d)=\log n$, direct summation gives
$$
\sum_{m\le x}P(x/m)=2xL_X-\log(X!)+x(1+\gamma_{\rm E}-\log x)H_X .
$$
This average is computable from integers. In Mellin space the summation multiplies the transform of $P$ by $\zeta(s)$, which cancels the very pole a hypothetical off-line zero would create. Möbius inversion recovers $P$ exactly, but taking absolute values in that inversion gives no square-root error estimate. The [untwisted moment calculation](untwisted_cone.md) proves a range of signs by retaining the signed Euler data.

Even on the fixed slope $j=p=k$, replacing the centered prime measure $d\psi-dx$ by its total variation loses an exponential factor. Write $Q(t)=wt^2/(w+t^2)^2$, $H=Q^k$, and $f(u)=\int H(t)e^{-itu}dt$. On the real line $\max Q=1/4$. For $0<\delta<\min(1/2,\sqrt w)$ set $t_*=\sqrt{w-\delta^2}-i\delta$. Then $|Q(t_*)|=[4(1-\delta^2/w)]^{-1}$. Fourier inversion, evenness and $|\Im t_*|<1/2$ give
$$
\int_0^\infty e^{u/2}|f(u)|\,du\ \ge\ \pi\,4^{-k}(1-\delta^2/w)^{-k}.
$$
This integral is the continuous contribution to the total-variation estimate, since $d\psi$ is atomic and $dx$ is continuous. The signed remainder in (4) is what allows the proof to retain cancellation.

## A one-sided integral over a finite interval of ordinary primes

Let $\theta(x)=\sum_{p\le x}\log p$ over primes, $I_X=[X,2X\log X]$, and $[a]_\pm=\max(\pm a,0)$. Either choice of sign gives the same ordinary limit:
$$
 \lim_{X\to\infty}\frac{\log\!\left(1+
 \displaystyle\int_{I_X}\left[\frac{\theta(x)-x}{\sqrt x}\right]_\pm\frac{dx}{x}\right)}{\log X}
 =\Delta,\qquad \Delta=\sup_{\rho}|\Re\rho-1/2|. \tag{*}
$$
In particular a subpower upper bound for **one** sign along **any** sequence $X\to\infty$ would prove all the moment inequalities. For each $X$ this is a finite calculation. Between consecutive primes $\theta(x)$ is constant and the integrand has an elementary antiderivative on each side of $x=\theta(x)$. Büthe proved $x-\theta(x)>0.05\sqrt x$ for $1\le x\le10^{19}$, so the positive integral is exactly zero on every window contained in that range. Proving a subpower bound along an unbounded sequence remains open here. [Büthe, Theorem 2](https://arxiv.org/abs/1511.02032)

Möbius inversion separates a part of this integral that can be estimated at square-root accuracy. On each dyadic block $[Y,2Y]$, a weighted average of at most four cutoffs near $Y^{2/3}$ accounts for the main term with root-mean-square error $O(\sqrt Y/\log^2 Y)$. For a smooth prime test, the remaining arithmetic can also be expressed as products of Möbius values at arguments at most $\exp(O(\sqrt{\log X\log\log X}))$. [Divisor bounds and the remaining sums](mobius_prime_bounds.md)

**A positive kernel that separates individual zeros.** Use the [Gaussian theta kernel](liouville_correlations.md#where-the-ordinary-summatory-function-reaches-its-square-root-bias) $K$ and put $k(v)=e^{-v/2}K(v)$. It is positive and even, with bilateral Laplace transform $\widehat k(s)=\xi(1/2+s)$. The first Gaussian term and the theta reflection give $k(v)\sim4\pi^2\exp(9|v|/2-\pi e^{2|v|})$ as $|v|\to\infty$.

Fix a zero $\rho$ of multiplicity $m$, write $\tau=\rho-1/2$ and take $\delta=\Re\tau\ge0$. Set $k_0=k$ and, for $1\le j\le m$, put
$$
 k_j(v)=e^{\tau v}\int_{-\infty}^v e^{-\tau y}k_{j-1}(y)\,dy .
$$
Inductively $\widehat k_j(s)=\widehat k(s)/(s-\tau)^j$ and $|k_j(v)|\le C_\rho k(v)$. Indeed $\widehat k_{j-1}(\tau)=0$, so at the right endpoint one can integrate from $v$ to $+\infty$ with a minus sign. At the left endpoint use the displayed formula. The stated tails of $k$ bound either tail integral, after the exponential prefactor, by $O_\rho(k(v)e^{-2|v|})$. This follows also by substituting $r=e^{2|y|}$. Positivity handles the compact part. Transforming $k_j'-\tau k_j=k_{j-1}$ verifies the induction including the removable value at $s=\tau$.

Write $V(u)=\sum_{\rho'}e^{(\rho'-1/2)u}/[\rho'(1-\rho')]$ on the whole real line. Reflection makes $V$ even, and the integrated explicit formula above gives $V(u)=E(e^u)$ for $u\ge0$. Convolution is termwise since $\sum_{\rho'}|\rho'(1-\rho')|^{-1}<\infty$ and the kernels have double-exponential tails. Consequently
$$
 k*V=0,\qquad (k_m*V)(u)=a_\rho e^{\tau u},\qquad
 a_\rho=\frac{m\,\xi^{(m)}(\rho)}{m!\,\rho(1-\rho)}\ne0 .
$$
The first identity removes every zero. The second retains exactly the chosen zero with its full multiplicity.

**Passage to the ordinary prime error.** Put $P=V'-V/2$, initially as a distribution on the log scale. It is represented by a locally integrable function. Indeed $x^2 R_0'(x)=\psi(x)-x$ almost everywhere for $x>1$, where $\psi(x)=\sum_{n\le x}\Lambda(n)$. The elementary correction in $E$ then gives
$$
 P(u)=\frac{\psi(e^u)-e^u}{e^{u/2}}+O(e^{-u/2})\qquad(u\ge1).
$$
The series for the correction in $E$ is continuous at $x=1$, and its derivative has at worst an integrable logarithmic singularity there. Even reflection preserves local absolute continuity. Chebyshev's bound and reflection give $P(u)=O(e^{|u|/2})$ for $|u|\ge1$. Differentiating the two convolution identities gives $k*P=0$ and $k_m*P=(\tau-1/2)a_\rho e^{\tau u}$. Since $|k_m|\le C_\rho k$ and $\tau\ne1/2$, it follows that
$$
 (k*[P]_+)(u)=(k*[P]_-)(u)=\tfrac12(k*|P|)(u)\gg_\rho e^{\delta u}.
$$
The same argument with $V$ itself proves this lower bound for the two signs of the integrated error $E$.

Take $B=\tfrac12\log u$. In the convolution at $u$, the part with $|v|>B$ and $|u-v|\ge1$ costs $O(\exp[(1/2-\pi/2)u])$ by the kernel tail. On $|u-v|<1$ the local $L^1$ norm of $P$ is finite and $k(v)$ is double-exponentially small. As $k$ is bounded, the unweighted integrals of both signs of $P$ over $[u-B,u+B]$ are therefore $\gg_\rho e^{\delta u}$. Choose $u-B=\log X$. The upper endpoint after exponentiation is $Xu<2X\log X$ for large $X$. The $O(e^{-u/2})$ correction contributes $o(1)$ to either sign on $I_X$. This proves the lower bound for $\psi$ separately for each zero.

For the matching upper bound take $T=\sqrt x/4$ in the truncated Riemann–von Mangoldt formula. The error is $O(\sqrt x\log x)$ and the zero count gives $\sum_{|\Im\rho|\le T}1/|\rho|\ll\log^2 T$. Thus $|\psi(x)-x|/\sqrt x\ll x^\Delta\log^2 x$. This gives upper exponent $\Delta$ on $I_X$. For the lower exponent take the supremum over fixed zeros after taking the lower limit in $X$. Finally $0\le\psi(x)-\theta(x)\ll\sqrt x$ by Chebyshev's bound applied to powers of primes. Dividing by $\sqrt x$ and integrating changes either one-sided integral by $O(\log(2\log X))$. This preserves each positive exponent. When $\Delta=0$, the upper bound and the $1$ inside the logarithm already give (*). [Truncated explicit formula, Theorem 1.1](https://arxiv.org/html/2402.04272v2) · [Pintz on oscillations in the prime number formula](https://personal.math.ubc.ca/~gerg/teaching/592-Fall2018/papers/1983.Pintz_r.pdf)

## A balanced bilinear sum for every slope

There is a fixed smooth real window $W$, supported in $[1/2,2]$, for which one centered bilinear sum suffices. Write $\psi(v)=\sum_{n\le v}\Lambda(n)$, let $\mu$ denote the Möbius function, and take $U=\sqrt{x}/(\log x)^2$ for large real $x$. Define
$$
 B_W(x)=\sum_{\ell\le 2x/U^2}
    \sum_{U<d\le 2x/(\ell U)}\mu(d)
       \int_{(U,\infty)} W(\ell d v/x)\,d(\psi(v)-v).
$$
The arithmetic factors $d,v$ both lie between $\sqrt x/(\log x)^2$ and $2\sqrt x(\log x)^2$. For every fixed $A>0$,
$$
 \sum_{n\ge1}\Lambda(n)W(n/x)=B_W(x)+O_{A,W}(x^{-A}). \tag{6}
$$
An upper bound $B_W(x)\le K_\epsilon x^{1/2+\epsilon}$ for every $\epsilon>0$ would prove positivity for every fixed slope. Equation (6) removes the unbalanced sums to arbitrary power accuracy using only integer divisor identities and Poisson summation.

### Choosing a window that detects every zero

Set $a_j=6\log 2/(\pi^2j^2)$ for $j\ge1$. Let $b$ be the density of a sum of independent random variables uniform on $[-a_j,a_j]$. Their total support is $[-\log2,\log2]$. Put $D=t\,d/dt$ and $W(t)=(1+D)^2 b(\log t)$. Its Mellin transform is
$$
 \widehat W(s)=\int_0^\infty W(t)t^{s-1}dt
       =(1-s)^2\prod_{j\ge1}\frac{\sinh(a_j s)}{a_j s}.
$$
The product converges locally uniformly, and $\sum_j a_j^2<\infty$ makes it nonzero wherever no factor vanishes. Thus $\widehat W$ has a double zero at 1 and is nonzero throughout $0<\Re s<1$. In particular both $\int W(t)dt$ and $\int W(t)\log t\,dt$ vanish.

The window satisfies $\|W^{(m)}\|_\infty\le C^{m+1}(m!)^2$. Indeed, differentiating each of the first $m$ uniform densities once costs at most $\prod_{j\le m}a_j^{-1}$ in total variation. The next density has sup norm $(2a_{m+1})^{-1}$ and convolution with one more makes the derivative continuous. This gives the stated derivative growth for $b$. Composition with $\log t$ on $[1/2,2]$, multiplication by an analytic function there, and two further derivatives preserve the bound after increasing $C$ (by the chain and product rules). Integrating the Fourier transform by parts $m$ times and choosing $m$ proportional to $\sqrt{|\xi|}$ gives $|\mathcal F W(\xi)|\ll e^{-c\sqrt{|\xi|}}$. The same estimate holds for $W(t)\log t$ and $H(t)=t^{-1}\int_t^\infty W(v)\,dv$. The first vanishing moment makes $H$ compactly supported in $[1/2,2]$, and integration by parts gives $\int H=\int W(t)\log t\,dt=0$. Thus for any $F$ of these three types, Poisson summation gives
$$
 \sum_{m\ge1} F(m/y)=O_W(y e^{-c\sqrt y})\qquad(y\ge1). \tag{7}
$$

To verify the one-sided implication, the Mellin integral of the left side of (6) against $x^{-s-1}dx$ on $(0,\infty)$ equals $-\widehat W(s)\zeta'(s)/\zeta(s)$ for $\Re s>1$. The double zero at 1 removes the pole, and the alternating eta series excludes real zeros in $(1/2,1)$. If the proposed upper bound holds, subtract the prime sum from $K x^{1/2+\epsilon}$ on $[1,\infty)$, increasing $K$ to make the difference nonnegative. Its Mellin integral has no real singularity to the right of $1/2+\epsilon$. Landau's theorem as in §2 then forces absolute convergence throughout that half-plane. The part of the original integral below 1 is entire since the prime sum vanishes near 0. Every nontrivial zero in that half-plane would give a pole with nonzero residue, since $\widehat W$ is nonzero there in the open strip. Letting $\epsilon\downarrow0$ and reflecting proves RH and hence the moment signs. Conversely, on RH the ordinary explicit formula gives $|\sum\Lambda(n)W(n/x)|\ll_W\sqrt x$, since $\widehat W$ decays faster than any power on vertical lines and the pole main term vanishes. Prime powers of order at least two contribute $O_W(\sqrt x)$ by Chebyshev's bound.

### Cancellation of the terms with a short divisor

Subscripts on arithmetic functions indicate truncation at $U$, $1(n)=1$, and $*$ is Dirichlet convolution. From $\Lambda*1=\log$ and $\mu*1=\mathbf1_{n=1}$ one obtains Vaughan's identity
$$
 \Lambda=\Lambda_{\le U}+\mu_{\le U}*\log
       -\mu_{\le U}*\Lambda_{\le U}*1+\mu_{>U}*\Lambda_{>U}*1.
$$
The first term is outside the support for large $x$. In the second term use (7) on $W(m/y)\log m$ by splitting $\log m=\log y+\log(m/y)$. In the third use (7) on $W(m/y)$ with $y=x/(d h)\ge x/U^2=(\log x)^4$. Both totals are $O_{A,W}(x^{-A})$ since the number and sizes of the coefficients grow at most polynomially and $e^{-c(\log x)^2}$ beats every inverse power. [Vaughan, *Estimates for sums over primes*, §17.2](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

It remains to center the fourth term. Replacing its prime measure above $U$ by $dv$ gives
$$
 U\sum_{d>U}\mu(d)\sum_{\ell\ge1}H(\ell dU/x).
$$
Extending $d$ to all positive integers gives $U H(U/x)=0$ by Möbius inversion. For the terms $d\le U$, use (7) for $H$ at $y=x/(dU)\ge(\log x)^4$. The entire continuous contribution is $O_{A,W}(x^{-A})$. This proves (6), including the correction from the moving lower endpoint.

### What the remaining sum measures

Write $M(t)=\sum_{n\le t}\mu(n)$, $R(t)=\psi(t)-t$, $Z=2x/U$, and $\eta_F=\sup_{U\le t\le Z}|F(t)|/t$. Integration by parts in each variable in $B_W$ gives the unconditional bound
$$
 |B_W(x)|\ll_W x\big(1+\log(2x/U^2)\big)^2\,\eta_M\eta_R. \tag{8}
$$
Indeed the two cumulative factors are $M(s)-M(U)$ and $R(t)-R(U)$, bounded by $2s\eta_M$ and $2t\eta_R$. The mixed derivative of $W(\ell st/x)$ is $(\ell/x)[W'(z)+zW''(z)]$ with $z=\ell st/x$. Integrating $st\ell/x$ on the support with $s,t>U$ costs $O_W((x/\ell)\log(2x/(\ell U^2)))$. Summing in $\ell$ proves (8). This retains a saving from each arithmetic factor. If the only available estimates on both factors are of size $t^\theta$, the bound at $x$ still has exponent $\theta$, up to powers of $\log x$.

The action on an oscillation explains this last difficulty more precisely. Replace $d(\psi(v)-v)$ in $B_W$ by $v^{z-1}dv$ for fixed $0<\Re z<1$, and call the resulting value $T_x(z)$. With $M_U(z)=\sum_{d\le U}\mu(d)d^{-z}$,
$$
 T_x(z)=x^z\widehat W(z)\big[1-\zeta(z)M_U(z)\big]+O_{A,z,W}(x^{-A}). \tag{9}
$$
For the proof, extend $d$ to all positive integers. Möbius inversion makes the integral exactly $x^z\widehat W(z)$. To subtract $d\le U$, put $S(y)=\sum_{\ell\ge1}W(\ell/y)$. For each such $d$ the integral over $0<v<\infty$ of $v^{z-1}S(x/(dv))$ equals $(x/d)^z\zeta(z)\widehat W(z)$, first for $\Re z>1$ by summation and then by analytic continuation. The integral is entire by (7) as $v\downarrow0$ and vanishing for $v>2x/d$. For $v\le U$, $x/(dv)\ge(\log x)^4$, so the sum of all lower-end errors is $O_{A,z,W}(x^{-A})$.

At any zero $\rho$ in the strip the multiplier in (9) is exactly 1. This holds at the certified critical-line zeros as well. Consequently, iterating the balanced identity on a hypothetical off-line oscillation would preserve its leading coefficient. A proof by this route still needs cancellation specific to the signed Möbius and prime factors in (6).

### Both signs of the balanced sum on each interval

The limit (*) also holds with $B_W(x)/\sqrt x$ as the integrand inside the sign brackets. In this case even a single critical-line zero forces the logarithmic integral of **each** sign to exceed a fixed positive constant on every sufficiently large $I_X$.

Indeed the explicit formula below represents $B_W(e^u)e^{-u/2}$, up to $O_W(e^{-3u/2})$ at large $u$, by $V_W(u)=-\sum_\rho\widehat W(\rho)e^{(\rho-1/2)u}$. This series converges absolutely on the whole real axis and has modulus $O_W(e^{\Delta|u|})$. Apply $k$ and $k_m$ from the proof of (*) to $V_W$. The first convolution vanishes. For a zero $\rho$ of order $m$, the second equals $-\widehat W(\rho)\xi^{(m)}(\rho)e^{(\rho-1/2)u}/(m-1)!$. Its coefficient is nonzero by the choice of $W$. The positivity and localization estimates in (*) apply without differentiation. The arithmetic remainder has integral $o(1)$ on $I_X$, which proves both conclusions.

### An ordinary prime sum from rank-zero elliptic curves

There is an untwisted geometric realization of the sum in (6) at square-root accuracy. Use the real window $W$ above. Let $\mathcal E_0(X)$ consist of the canonical short Weierstrass models $E:y^2=x^3+Ax+B$ of naive height $\max(4|A|^3,27B^2)\le X^9$ having both algebraic and analytic rank zero. At a good prime put $a_p(E)=p+1-\#E(\mathbf F_p)$. Then
$$
 \frac1{|\mathcal E_0(X)|}\sum_{E\in\mathcal E_0(X)}
 \ \sum_{p\ {\rm good}}\frac{a_p(E)^2}{p}\log p\,W(p/X)
 =\sum_{m\ge1}\Lambda(m)W(m/X)+O_W(\sqrt{X\log X}).
$$
The same estimate holds for the root mean square of the individual differences from the prime sum. In particular a one-sided $O_{\epsilon,W}(X^{1/2+\epsilon})$ bound on the curve average, for each $\epsilon>0$ and all sufficiently large $X$, would suffice for positivity at every fixed slope. The height cutoff is polynomial in the prime scale. [Bhargava and Shankar, Theorems 4 and 6 and Corollary 7](https://annals.math.princeton.edu/2015/181-2/p04)

For the proof first sample *all* integer pairs in the height box uniformly. At $p>3$ define $\tau_p=-\sum_{v\bmod p}(\frac{v^3+Av+B}{p})$ even for singular models, and put $Y_p=\tau_p^2/p$. For uniform $A,B\bmod p$,
$$
 0\le Y_p\le4,\qquad \mathbb E_p Y_p=1-1/p.
$$
The bound follows from Hasse's inequality at good reduction. A singular cubic is $(v-r)^2(v+2r)$, giving $|\tau_p|\le1$. To compute the mean, expand the character sum squared. For distinct $v,w$ the two cubic values are independent and uniform because their affine map in $(A,B)$ is invertible. Each of the $p$ diagonal terms has expectation $1-1/p$. This is the elementary second moment underlying the vertical distribution of elliptic traces. [Birch, *How the number of points of an elliptic curve over a fixed prime field varies*](https://doi.org/10.1112/jlms/s1-43.1.57)

Write $w_p=(\log p)W(p/X)$, $P=\sum_p w_p$, and $S=\sum_p w_pY_p$. The shorter side of the height box has length $\asymp X^3$. Its distribution modulo $m$, in the two coordinates together, differs from uniform in total variation by $O(m/X^3)$ for $m\le4X^2$, by counting representatives in each coordinate. For $p\ne q$ the product $(Y_p-\mathbb E_pY_p)(Y_q-\mathbb E_qY_q)$ has mean zero modulo $pq$. In the box its mean is $O(pq/X^3)$. The diagonal contribution is bounded. Thus
$$
 \mathbb E_{\rm box}|S-P|^2
 \ll_W \sum_{p\asymp X}|w_p|^2
 +X^{-3}\left(\sum_{p\asymp X}p|w_p|\right)^2
 +\left(\sum_{p\asymp X}|w_p|/p\right)^2
 \ll_W X\log X
$$
by Chebyshev's estimate for primes. Here the centering bias $\sum w_p/p$ is $O_W(1)$. Prime powers of order at least two change $P$ by $O_W(\sqrt X)$. Omitting singular reductions from $S$ costs $O_W(1)$ even using all primes in the window, since there $Y_p\le1/p$.

Canonical nonsingular models have positive density in the box (the local minimality exclusions have densities $p^{-10}$). Bhargava and Shankar give a positive lower proportion of curves of both ranks zero among those canonical models. Restricting the nonnegative mean square to $\mathcal E_0(X)$ therefore costs a bounded factor. Cauchy–Schwarz proves the assertion about the mean.

The same proof transfers the prime sum after multiplying $w_p$ by any prescribed complex numbers of modulus at most one, independent of $E$. In particular it preserves a character phase $\chi(p)$ or the indicator of either Liouville sign $\lambda(p+d)$ at a fixed additive shift. The bound holds for each choice with the same constant. The rank theorem supplies the density for this restriction. A geometric upper bound for the signed curve average itself is still needed. Quadratic twisting preserves $a_p(E)^2$ at common good primes, so averaging twists of just one curve would leave these coefficients unchanged.

**A test on a positive fraction of rank-zero curves.** Write $Y=2X\log X$, use the *same* family $\mathcal E_0(Y)$ throughout $[X,Y]$, and define
$$
 S_E(t)=\sum_{\substack{3<p\le t\\p\ {\rm good}}}
             \frac{a_p(E)^2}{p}\log p,\qquad
 J_E(X)=\int_X^Y\left[\frac{S_E(t)-t}{\sqrt t}\right]_+\frac{dt}{t}.
$$
If $J_\theta(X)$ denotes the integral in (*) with the positive sign, then
$$
 \mathbb E_{\mathcal E_0(Y)}|J_E(X)-J_\theta(X)|
       \ll\sqrt{\log X}\log\log X .
$$
Indeed use $w_p=\log p$ for $3<p\le t$ in the preceding second moment. The three terms are $O(t\log t)$, $O(t^4/Y^3)$ and $O(\log^2 t)$. The omitted singular reductions cost $O(\log t)$ and primes 2 and 3 cost $O(1)$. The conditional mean absolute difference between $S_E(t)$ and $\theta(t)$ is therefore $O(\sqrt{t\log t})$ uniformly for $X\le t\le Y$. The positive-part map is 1-Lipschitz. Integrating this error gives the estimate.

Consequently it suffices to prove $J_E(X)\le X^{o(1)}$ on a fixed positive fraction of $\mathcal E_0(Y)$ along any unbounded sequence of $X$. On any subset of relative size at least $\delta>0$, the conditional mean of $|J_E-J_\theta|$ is at most $1/\delta$ times the displayed bound. This gives $J_\theta(X)=X^{o(1)}$ in the sense of a subpower upper bound, and (*) then yields $\Delta=0$. Rank zero gives a family in which to seek this inequality. Proving it for a positive fraction of that family is the open arithmetic step.

### Square-root normalization on separated frequency intervals

The [spacing estimate for ordinary zeta](prime_positivity_region.md#positivity-on-intervals-at-arbitrarily-large-slopes) gives a partial evaluation of the signed bilinear sum at arbitrarily high frequencies. Use one of its closed intervals $I_0$ with center $t_0$, half-length $bh/4$ and single simple critical-line zero. Set $\lambda=2/(bh)$ and fix $u_*>0$ large enough that (6) holds for $x\ge e^{u_*}$. For $Y\to\infty$, uniformly in $\tau\in I_0$,
$$
 \begin{aligned}
 &\frac{1}{\sqrt{4\pi\lambda Y}}\int_{u_*}^\infty B_W(e^u)
     e^{-(1/2+i\tau)u-(u-Y)^2/(4\lambda Y)}\,du\\
 &\qquad=-\widehat W(1/2+it_0)\,
     e^{i(t_0-\tau)Y-\lambda(t_0-\tau)^2Y}
        +O_{I_0,W}(e^{-c_{I_0}Y})
 \end{aligned}
$$
for some $c_{I_0}>0$. At the center the average converges to the nonzero coefficient of its critical-line zero. The smoothing is in $\log x$ and the normalization removes the factor $\sqrt x$.

Indeed the ordinary explicit formula and (6) give
$B_W(e^u)=-\sum_\rho\widehat W(\rho)e^{\rho u}+O_W(e^{-u})$ for large $u$. The pole at 1 is removed by $\widehat W(1)=0$, and the trivial zeros contribute $O_W(e^{-2u})$ since the lower support endpoint of $W$ is $1/2$. The zero coefficients are absolutely summable by vertical decay. Put $\delta=\Re\rho-1/2$. For $\delta<-1/(8\lambda)$ split the integral at $Y/2$. The Gaussian tail on the left and $e^{\delta u}$ on the right give an exponentially small bound. For the remaining zeros, extending the integral to the whole real axis costs an exponentially small error uniformly in $\rho$. Indeed, on $u\le u_*$ the exponent is at most $-Y/(4\lambda)+(\delta+1/(2\lambda))u$, and the linear coefficient is bounded away from zero. The transform of each remaining mode then has modulus
$\exp\{Y[\delta+\lambda(\delta^2-(\Im\rho-\tau)^2)]\}$. For off-line zeros, (6) of the spacing proof gives $|\Im\rho-\tau|\ge|\delta|+3bh/4$, making this exponent uniformly negative after division by $Y$. Negative ordinates also satisfy the distance bound since $I_0$ lies at large positive height. For every other critical-line zero there is a positive distance from $I_0$. The mode at $t_0$ gives the displayed main term. The error from the explicit formula is exponentially small by the same split at $Y/2$. This evaluation controls a smoothed signed sum on the stated intervals. A one-sided bound for $B_W(x)$ on all sufficiently large scales remains unproved.
