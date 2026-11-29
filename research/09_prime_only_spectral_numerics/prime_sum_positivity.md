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
