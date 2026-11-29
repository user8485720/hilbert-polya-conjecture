# A prime-moment Jacobi operator for the completed zeta function

Logarithmic derivatives at one point of absolute Euler convergence determine a sequence of moments. Orthogonalization and traces turn them into a self-adjoint operator as soon as the moment form is positive. The traces recover repeated zeros as eigenspace dimensions. Section 2 shows that positivity is equivalent to RH. The companion proof obtains it from a one-sided estimate for weighted prime sums and an auxiliary twist theorem. Zhang previously applied the Hausdorff moment problem to genus-zero entire functions and obtained criteria for RH and Dirichlet GRH. [Arithmetic positivity proof](prime_sum_positivity.md) · [Zhang, *An Application of Hausdorff Moment Problem*](https://arxiv.org/abs/2303.09396)

## 1. Moments evaluated from prime powers

Put

$$
\xi(s)=\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s),\qquad
F(w)=\xi(1/2+\sqrt w),\qquad \Xi(t)=F(-t^2).
$$

The functional equation makes the choice of square root immaterial. The even Taylor series at the center gives an entire $F$ of order $1/2$, since $\xi$ has order one. Also $F(0)>0$. Indeed, the alternating eta series is positive at $1/2$, so $\zeta(1/2)=\eta(1/2)/(1-\sqrt2)<0$. Thus RH is equivalent to every zero of $F$ being strictly negative real. [Completed zeta and its functional equation](https://dlmf.nist.gov/25.4#E3) · [Order and change of variable, Zhang §1](https://arxiv.org/pdf/2303.09396)

Fix $w_0=a^2$ with $a>1/2$, and let $s_0=1/2+a$. For $k\ge1$ set

$$
p_k(w_0)=\frac{(-1)^{k-1}}{(k-1)!}
\left.\frac{d^k}{dw^k}\log F(w)\right|_{w=w_0}.
$$

These real numbers have the following arithmetic formula. Write $D=(2s-1)^{-1}d/ds$, let $\psi=\Gamma'/\Gamma$, and let $\Lambda(n)$ be the von Mangoldt function. Then

$$
p_k(w_0)=\frac{(-1)^{k-1}}{(k-1)!}
\left.D^{\,k-1}\left[
\frac{1}{2s-1}
\left(\frac1s+\frac1{s-1}-\frac12\log\pi
+\frac12\psi(s/2)-\sum_{n\ge2}\frac{\Lambda(n)}{n^s}\right)
\right]\right|_{s=s_0}.
$$

Indeed $D=d/dw$ on this branch, and the series is $-\zeta'/\zeta$. Each fixed differentiation is justified uniformly on a small closed disk about $s_0$ contained in $\Re s>1$, using absolute convergence with the required powers of $\log n$. A finite prime cutoff approximates these numbers. Exact moments use all prime powers and the displayed completion factors. [Euler product](https://dlmf.nist.gov/25.2#E11)

## 2. The exact positivity condition

Use the unnormalized sequence $b_n=w_0^n p_{n+1}(w_0)$ for $n\ge0$. The following are equivalent at **one fixed** $w_0>1/4$.

1. Every zero of $\xi$ lies on the critical line.
2. For all integers $n,j\ge0$,
   $$
   \sum_{\ell=0}^{j}(-1)^\ell {j\choose\ell} b_{n+\ell}\ \ge\ 0.
   $$

**Forward direction.** Under RH the distinct zeros of $F$ are $-\gamma^2$ with $\gamma>0$. Write $m_\gamma$ for their orders. The genus-zero product and $F(0)\ne0$ give

$$
\frac{F(w)}{F(0)}=\prod_{\gamma>0}(1+w/\gamma^2)^{m_\gamma},
\qquad
p_k(w_0)=\sum_{\gamma>0}m_\gamma x_\gamma^k,\qquad
x_\gamma=(w_0+\gamma^2)^{-1}.
$$

The product converges locally uniformly and $\sum m_\gamma/\gamma^2<\infty$. The finite measure $\sum m_\gamma x_\gamma\delta_{w_0x_\gamma}$ on $[0,1]$ has moments $b_n$. The finite difference in condition 2 integrates $y^n(1-y)^j$ against this measure.

**Reverse direction.** The Hausdorff moment theorem gives a finite positive measure $\mu$ on $[0,1]$ with moments $b_n$, of total mass $b_0$. The Taylor expansion near $w_0$ identifies the logarithmic derivative with

$$
S(w)=\int_{[0,1]}
\frac{d\mu(y)}{1+((w-w_0)/w_0)y}.
$$

Indeed its coefficient of $(w-w_0)^n$ is $(-1)^n p_{n+1}(w_0)$. The denominator stays away from zero uniformly in $y$ on compact subsets of $\mathbb C\setminus(-\infty,0]$, so $S$ is holomorphic there. The identity theorem gives $F'=SF$ everywhere on this connected slit plane. A zero of positive order there would give unequal vanishing orders on the two sides. Hence every zero of $F$ belongs to $(-\infty,0)$, which proves RH. This also shows that any positive representing measure has precisely the atoms in the preceding paragraph, by uniqueness of moments on a compact interval. [Hausdorff theorem in Zhang §2](https://arxiv.org/pdf/2303.09396)

### Growth of the Bernstein diagonals

Write $d_{n,j}=\sum_{\ell=0}^j(-1)^\ell {j\choose\ell}b_{n+\ell}$. For $N\ge0$ define the total variation of the degree-$N$ Bernstein coefficients of this moment functional by

$$
V_N=\sum_{r=0}^N {N\choose r}|d_{r,N-r}|.
$$

Its exponential growth rate has the following exact formula, without a hypothesis on the zeros. In the supremum $\rho$ ranges over all nontrivial zeta zeros and $u_\rho=(\rho-\tfrac12)^2$.

$$
\lim_{N\to\infty} V_N^{1/N}
=\sup_\rho\frac{w_0+|u_\rho|}{|w_0-u_\rho|}
=\sup_\rho\left(1+
\frac{4w_0(\Re\rho-\tfrac12)^2}{|w_0-u_\rho|^2}\right)^{1/2}.
$$

**Proof.** Apply the genus-zero product of $F$ to its distinct zeros $u$, with positive integer orders $m_u$. Each $u$ corresponds to one pair $\rho,1-\rho$ of the same order. The map has nonzero derivative at both members since $F(0)>0$. The Euler product gives $F(w_0)\ne0$. Define $x_u=(w_0-u)^{-1}$ and $y_u=w_0x_u$. Then $\sum_u m_u|x_u|<\infty$, $x_u\ne0$, and the sole possible accumulation point of the $y_u$ is zero. There is no atom there. Logarithmic differentiation and the binomial theorem give

$$
d_{r,N-r}=\sum_u m_u x_u y_u^r(1-y_u)^{N-r}.
$$

It follows that $V_N\le(\sum_u m_u|x_u|)R^N$, where $R=\sup_u(|y_u|+|1-y_u|)$. Substitution gives $R=\sup_u(w_0+|u|)/|w_0-u|$. Subtracting the squared denominator from the squared numerator gives $2w_0(|u|+\Re u)=4w_0(\Re\rho-\tfrac12)^2$, proving the second expression.

If $R>1$, the supremum is attained at some $y_*$ since $y_u\to0$. Choose $|v|=1$ so that $v y_*$ and $1-y_*$ have the same argument. Neither term vanishes and $v\ne1$. Put $h_u=1-y_u+vy_u$ and $T_N(v)=\sum_{r=0}^N {N\choose r}d_{r,N-r}v^r$. Then $|h_*|=R$, $|T_N(v)|\le V_N$, and $T_N(v)=\sum_u m_u x_u h_u^N$. The map $y\mapsto1+(v-1)y$ is injective. Since $h_u\to1$, only finitely many $h_u$ have modulus $R$ and the rest have moduli bounded by some $r_0<R$. Let $Q(t)=\sum_{k=0}^\ell q_k t^k$ be the product of the factors $t-h_u$ over the other points of modulus $R$ (the empty product is $1$). It follows that
$$
\sum_{k=0}^{\ell}q_k T_{N+k}(v)
=m_*x_*Q(h_*)h_*^N+O(r_0^N).
$$
The error bound uses $\sum m_u|x_u|<\infty$ and boundedness of $Q$ on the set of $h_u$. The leading coefficient is nonzero. Finally, $d_{r,j}=d_{r+1,j}+d_{r,j+1}$ and Pascal's identity give $V_N\le V_{N+1}$. The modulus on the left is thus at most $V_{N+\ell}\sum_k|q_k|$. Together with the upper bound, this gives $cR^N\le V_N\le CR^N$ for all sufficiently large $N$, with $c,C>0$.

If $R=1$, the squared formula forces $\Re\rho=1/2$ for every zero. The positive measure in §2 then gives $V_N=b_0$ by summing the Bernstein basis. Here $b_0=\sum_\gamma m_\gamma/(w_0+\gamma^2)>0$ since $\xi$ has zeros. Thus the growth rate is exactly one in this case as well.

**Arithmetic consequence.** RH is equivalent to the upper bound $V_N\le C_\varepsilon e^{\varepsilon N}$ for every $\varepsilon>0$ at one fixed $w_0$. Even before positivity, $\sum_r{N\choose r}d_{r,N-r}=b_0$ by the binomial identity. Hence $V_N=b_0+2\sum_r{N\choose r}(-d_{r,N-r})_+$. An upper estimate of this subexponential size for the aggregate negative part alone would establish the positivity needed below. The [weighted prime-sum proof](prime_sum_positivity.md) obtains positivity in every degree and therefore gives $V_N=b_0$. Deriving this bound from the untwisted Euler formula in §1 alone remains a separate problem.

### Positivity on cones suffices

At $w_0=961/4$ one can weaken the arithmetic target further. It is enough that **for each fixed $C>0$ there is $n_C$ such that $d_{n,j}\ge0$ whenever $n\ge n_C$ and $0\le j\le C(n+1)$**. The threshold can depend arbitrarily on $C$.

Indeed, all nontrivial zero heights satisfy $|\Im\rho|>1$, already implied by the [local disk count](first_zero_rouche.md). Writing $z=(\rho-1/2)/i$ gives $y=w_0/(w_0+z^2)$. Since $\Re z^2>0$, both $|y|$ and $|1-y|$ are less than one. Thus $|d_{r,N-r}|\le M=\sum_u m_u|x_u|$ uniformly in both indices, even if RH fails. For fixed $0<\eta<1/2$, the cone hypothesis with $C=1/\eta$ makes every term with $r\ge\eta N$ nonnegative for large $N$. The weighted negative part is bounded by
$$
M\sum_{r<\eta N}\binom Nr\le M\exp\{N[-\eta\log\eta-(1-\eta)\log(1-\eta)]\}.
$$
The binomial bound follows by summing the binomial probabilities with success probability $\eta$. Sending $\eta$ to zero gives the subexponential bound and hence RH. Conversely RH gives positivity on every cone by §2. The [finite-height argument](prime_positivity_region.md#what-a-verified-finite-height-gives-at-all-degrees) proves this condition for all $C\le (3\cdot10^{12}-8)^2/w_0$. The [weighted prime-sum argument](prime_sum_positivity.md) covers arbitrary fixed slopes. The finite-height bound quantifies what follows from the published verification alone.

## 3. Cyclic Jacobi matrices and recovery of multiplicities

A [real-axis construction](real_axis_operator.md) gives a self-adjoint operator for the critical-line zeros even before full positivity is known. A positive integral supplies each unit of multiplicity. A single resolvent trace measures whether its spectrum accounts for the full divisor.

Assume condition 2. Drop $w_0$ from the notation for $p_k$, and set $p_k^{(1)}=p_k$ for $k\ge1$. At stage $r$ form the polynomial metric

$$
\langle f,g\rangle_r=
\sum_{i,j}\overline{f_i}\,g_j\,p_{i+j+1}^{(r)},
\qquad f(x)=\sum_i f_i x^i,\quad g(x)=\sum_j g_j x^j .
$$

If $p_1^{(r)}=0$, terminate. Otherwise quotient by null polynomials, complete, and call the resulting Hilbert space $K_r$. On it let $J_r$ be multiplication by $x$. Orthogonalizing $1,x,x^2,\ldots$ with positive leading coefficients puts $J_r$ in real symmetric Jacobi form. In finite dimension orthogonalization ends at the first dependent monomial. Define the next moments by

$$
p_k^{(r+1)}=p_k^{(r)}-\operatorname{Tr}_{K_r}(J_r^k),\qquad k\ge1.
$$

The definition uses only the moments and ordinary operator traces. Its validity and the size of each eigenspace follow by induction. At stage $r$ the moment formula is

$$
p_k^{(r)}=\sum_{\gamma>0}(m_\gamma-r+1)_+ x_\gamma^k .
$$

This holds at $r=1$ by §2. The metric at stage $r$ is therefore the $L^2$ metric of

$$
\nu_r=\sum_{m_\gamma\ge r}(m_\gamma-r+1)x_\gamma\,\delta_{x_\gamma}.
$$

Polynomials are dense because the measure is finite with compact support in $[0,1/w_0]$. Consequently $J_r$ is bounded, positive, self-adjoint and injective. Its normalized point indicators form an orthonormal eigenbasis, with exactly **one** vector at each $x_\gamma$ with $m_\gamma\ge r$. These points can accumulate only at zero. Their sum is at most $p_1$, so $J_r$ is trace class and $\operatorname{Tr}J_r^k=\sum_{m_\gamma\ge r}x_\gamma^k$. Subtracting this trace proves the asserted formula at $r+1$. In particular a zero value of $p_1^{(r)}$ means $\nu_r=0$ and every remaining moment vanishes. Stages of finite nonzero dimension use the same trace identity.

Take $K=\bigoplus_r K_r$ over the nonzero stages and $J=\bigoplus_r J_r$. Every $x_\gamma$ occurs once in each of exactly $m_\gamma$ layers. By summing the nonnegative traces,

$$
\operatorname{Tr}_K J=\sum_{\gamma>0}m_\gamma x_\gamma=p_1<\infty .
$$

Thus $J$ is positive, injective and trace class, including when the number of nonzero layers is infinite. The factor $m_\gamma$ in a scalar measure changes an eigenvector's norm. The repeated layers supply the $m_\gamma$ independent eigenvectors needed by an ordinary trace or determinant. No atom search, numerical mass rounding or supplied list of zeros enters the recursion.

For a finite example, take $F(w)=(w+1)^2(w+9)$ at $w_0=1$. The logarithmic derivatives give $p_k=2(1/2)^k+(1/10)^k$. The first multiplication matrix contributes $(1/2)^k+(1/10)^k$ to the trace. The remaining moments are $(1/2)^k$, so the second stage has one eigenvalue $1/2$ and the third stage is empty. In the signed operator, each of $+1,-1$ consequently occurs twice and each of $+3,-3$ once.

## 4. The signed generator and its ordinary paired determinant

The support formula and the discreteness of the zeros give $\|J\|<1/w_0$. Define on $K$ the positive operator $A=(J^{-1}-w_0 I)^{1/2}$ by spectral calculus. If $E_J$ is the spectral measure of $J$, its domain is

$$
\mathcal D(A)=\left\{v\in K:
\int_{(0,1/w_0)}(x^{-1}-w_0)\,d\langle v,E_J(x)v\rangle<\infty\right\}.
$$

Then $H=A\oplus(-A)$ on $\mathcal D(A)\oplus\mathcal D(A)$ is self-adjoint. Its eigenvalues are $+\gamma,-\gamma$, each of multiplicity $m_\gamma$. Its resolvent is compact because these eigenvalues have finite multiplicity and escape to infinity. In particular $(A^2+w_0I)^{-1}=J$.

On the **positive half** $K$, $A^{-2}=J(I-w_0J)^{-1}$ is trace class. The ordinary Fredholm determinant on this space counts each positive and negative pair once. For every complex $t$,

$$
\det\nolimits_K(I-t^2 A^{-2})
=\frac{\det_K(I-(w_0+t^2)J)}{\det_K(I-w_0J)}
=\prod_{\gamma>0}(1-t^2/\gamma^2)^{m_\gamma}
=\frac{\Xi(t)}{\Xi(0)} .
$$

The denominator is nonzero by the norm bound. The equality follows either by multiplicativity of Fredholm determinants or directly by their absolutely convergent products. Taking this quadratic determinant on both signed copies would square the target.

## 5. What finite computations establish

The Jacobi prescription is an infinite reconstruction. If $P_N$ projects onto the first $N$ orthonormal polynomials of a stage, the projections increase strongly to the identity (and eventually equal it at a finite stage). Trace-class approximation gives $P_NJ_rP_N\to J_r$ in trace norm. Telescoping powers gives the same convergence for every fixed positive power. Thus every trace subtraction has a limit of finite-matrix traces. This fact supplies no truncation bound for an individual computation. Finite Euler sums, rounding a small residual trace to zero, or finitely many positive moment matrices alone do not certify the global operator or a zero order.

There is also an unconditional explanation for some finite positivity. Write $w=a^2\to+\infty$. On disks $|z-w|\le c w$ with fixed $0<c<1$, the right branch stays in the Euler half-plane for sufficiently large $w$. Stirling's formula and absolute Euler convergence give, with compatible logarithms,

$$
\log F(z)=\tfrac14\sqrt z\log z+O(\sqrt w).
$$

For each fixed $k\ge1$, Cauchy's estimates on a smaller disk bound the $k$th derivative of the remainder by $O_k(w^{1/2-k})$. Differentiating the leading term therefore gives

$$
p_k(w)=
\frac{\Gamma(k-\tfrac12)}{8\sqrt\pi\,\Gamma(k)}
w^{1/2-k}\log w+O_k(w^{1/2-k}).
$$

It follows that $w^n p_{n+1}(w)/p_1(w)\to {2n\choose n}/4^n$ for each fixed $n$. These are the moments of $dy/(\pi\sqrt{y(1-y)})$ on $(0,1)$. Every fixed normalized difference from §2 tends to the integral of $y^n(1-y)^j$ against this density, which is strictly positive. Likewise every fixed-size normalized moment matrix tends to a positive definite arcsine moment matrix. The base point required for this argument may grow with the chosen degrees. Section 2 requires positivity at every degree at the same base point. [Stirling expansion and sector of validity](https://dlmf.nist.gov/5.11#E1)


### A six-point quadrature and the first zeta ordinate

Take $s_0=16$, so $w_0=961/4$. Euler powers $q^k\le4096$ supply the prime part of the calculation. For each Taylor coefficient of $\log\zeta$ in the $s$ variable, the omitted prime-power tail has modulus at most $4096^{-14}/14$: use $(\log m)^r/r!\le m$ and sum $m^{-15}$ beyond the cutoff. Outward-rounded intervals and Euler–Maclaurin bounds for the gamma factor give twelve enclosures $b_0,\ldots,b_{11}$. Writing $L(y^n)=b_n$, the certificate establishes all of the following.

| Quantity | Certified result |
| --- | --- |
| Hausdorff differences $d_{n,j}$, $n+j\le11$ | All 78 are strictly positive. |
| $H=(b_{i+j})$, $X=(b_{i+j+1})$, $0\le i,j<6$ | $H$, $X$ and $H-X$ are positive definite by interval elimination. |
| Generalized eigenvalues of $Xv=\lambda Hv$ | Six distinct nodes in $(0,1)$, each in an interval of width $2^{-44}$. Their six positive quadrature weights reproduce $L$ through degree 11. |

The quadrature statement follows by applying $L$ to polynomial division by the monic degree-six orthogonal polynomial. Its roots are the pencil eigenvalues, and its products with polynomials of degree at most five integrate to zero. Lagrange interpolation determines the weights. The calculation uses no reference ordinates. [Certificate program](certify_euler_moments.py) · [Exact interval endpoints and weights](euler_moment_certificate.json)

**Locating a zero from the moments.** The same twelve numbers give
$$
14.134722 < \gamma_1 < 14.134802,\qquad m_{\gamma_1}=1.
$$
For this conclusion we also use the published verification that all zeros through height $1000$ are on the line. The calculation uses no heights of individual zeros from that verification. The following sign argument allows arbitrary off-line zeros above $1000$. [Platt and Trudgian](https://arxiv.org/abs/2004.09765)

Let $c$ be the lower endpoint for the largest node and
$P(y)=\prod_{i=1}^5(y-r_i)$, where the $r_i$ are the rational midpoints of the other five node intervals. The certificate gives $r_i>1/200$, $\max r_i<c$, $c>1/2$, and $L((y-c)P^2)>0$. For each zero with positive ordinate $t$, write $z=t-i(\Re\rho-1/2)$ and $y=w_0/(w_0+z^2)$. The genus-zero identity gives $w_0 L(f)=\sum_\rho m_\rho y f(y)$ for every polynomial $f$, with the sum over distinct zeros of positive ordinate.

For $t>1000$, the bounds $|y|<1/4000$ and $|\arg y|<1/1000$ follow from the real and imaginary parts of $w_0+z^2$. Each factor $1-y/r_i$ has argument of modulus at most $\arcsin(1/20)<0.051$, and $|\arg(1-y/c)|<0.001$. Factoring out the real constants in $P^2$ and $y-c=-c(1-y/c)$ now shows
$$
\Re\{y(y-c)P(y)^2\}<0,\qquad \Re\{y^2P(y)^2\}>0
\qquad(t>1000).
$$
Below height $1000$ the $y$ are real. The sign of $L((y-c)P^2)$ therefore forces at least one real $y>c$ there. Let $y_1$ be the largest such point. It corresponds to the smallest positive ordinate. The second sign and positivity of all the other real contributions give
$$
m_{\gamma_1}\,y_1^2P(y_1)^2 \le w_0 L(yP^2).
$$
The function $y^2P(y)^2$ increases strictly for $y\ge c$. Interval arithmetic gives $2c^2P(c)^2>w_0 L(yP^2)$, so this zero is simple. Rational bisection bounds $y_1$ from above. The change of variable $\gamma_1=\sqrt{w_0/y_1-w_0}$ gives the displayed interval. This last inequality is what turns the finite calculation into an enclosure of an individual ordinate.

For an independent identification by an argument-principle count, see the [theta-kernel certificate](first_zero_rouche.md). For positivity in infinite ranges of degrees, see the [explicit-formula estimates](prime_positivity_region.md).
