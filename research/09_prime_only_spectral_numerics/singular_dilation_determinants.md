# Singular values of the arithmetic dilation operator

Let $R=R_b$ be the [compression of multiplication by $1/(s+b)$](dilation_quotient.md#the-full-euler-trace-and-determinant) to the arithmetic Hardy space $K$, with $b>0$. The singular values of its powers measure how close the normalized prime dilations come to preserving norm. At every power $n$ their Fredholm determinant
$$
 J_n(y)=\det\bigl(I+yR^n(R^*)^n\bigr),\qquad y\ge0,
$$
can be computed from $n$ evaluations of the completed zeta function and its shift, and a matrix of order $n$. The zeros of zeta do not enter the computation. The limiting determinant measures the total squared horizontal displacement of the zeros.

## The first power

Write $\Theta(s)=\xi(s)/\xi(1+s)$ and $k_z(s)=(1-\Theta(s)\overline{\Theta(z)})/(s+\bar z)$. For $c=\sqrt{b^2+y}$ one has
$$
 J_1(y)=
 \frac{(b+c)\xi(1+c)^2+(c-b)\xi(c)^2}
      {2c\,\xi(1+b)^2}.
$$
For $b>1$ both evaluations are in the half-plane of absolute convergence of the ordinary Euler product. In particular the formula gives the entire singular-value determinant on the positive axis using real arguments alone. Its derivative at zero is $\|R\|_2^2=L/b-(1-\Theta(b)^2)/(4b^2)$, where $L=\xi'(1+b)/\xi(1+b)$.

## The finite matrix at every power

Take $y>0$, let $d(s)=(s+b)^n$, and choose the monic real polynomial $p(s)=\prod_{j=1}^n(s+c_j)$ with $\Re c_j>0$ satisfying
$$
 p(s)p(-s)=(b^2-s^2)^n+y.
$$
The right side is positive on the imaginary axis and has simple roots in opposite pairs. Thus the prescription determines $p$. Set $w_j=\bar c_j$ and form the Hermitian matrices
$$
 W_{jk}=\frac{d(-c_j)\overline{d(-c_k)}+y}
 {(c_j+\bar c_k)p'(-c_j)\overline{p'(-c_k)}},
 \qquad G_{ij}=k_{w_j}(w_i).
$$
Then
$$
 J_n(y)=
 \left|\prod_{j=1}^n\frac{\xi(1+c_j)}{\xi(1+b)}\right|^2
 \det_{\mathbb C^n}(I-WG).
$$
The correction determinant belongs to $(0,1]$. At $n=1$, $W=c-b$, giving the first formula. At $n=2$, $c_1,c_2=\sqrt{b^2\pm i\sqrt y}$ have real part greater than $b$. More generally for $n\ge2$ one has $\Re c_j\ge b\sin(\pi/n)$ throughout the integration range. Indeed $c_j^2=b^2-t e^{i\theta}$ with $t=y^{1/n}$ and $\theta$ an odd multiple of $\pi/n$. For $\cos\theta>0$ the minimum of $(|b^2-te^{i\theta}|+b^2-t\cos\theta)/2$ in $t$ is $b^2\sin^2\theta$, and for $\cos\theta\le0$ it is $b^2$. Thus $b\sin(\pi/n)>1$ suffices for direct, absolutely convergent Euler products at every node. At other anchors $\xi(c_j)$ can be evaluated by continuation of the same untwisted function.

**Proof.** For a bounded analytic multiplier $g$, write $T_g=P_KM_g|_K$. The orthogonal complement of $K$ is invariant under analytic multiplication, so $T_gT_h=T_{gh}$. The functions $a=d/p$ and $e=\sqrt y/p$ satisfy $|a|^2+|e|^2=1$ on the imaginary axis. Multiplication by the row $(a,e)$ is therefore a contraction from two copies of the Hardy space to one. Its positive defect has reproducing kernel
$$
 \frac{1-a(s)\overline{a(z)}-e(s)\overline{e(z)}}{s+\bar z}
 =\frac{p(s)p(\bar z)-d(s)d(\bar z)-y}
 {(s+\bar z)p(s)p(\bar z)}.
$$
The numerator vanishes at $s=-\bar z$. Division by $s+\bar z$ leaves degree at most $n-1$ in each variable. Partial fractions now give the coefficients $W_{jk}$ on $(s+c_j)^{-1}(\bar z+\bar c_k)^{-1}$. Projection to $K$ replaces $(s+c_j)^{-1}$ by $k_{w_j}$. With $Vv=\sum_j v_j k_{w_j}$ the compressed defect is $VWV^*$ and $V^*V=G$. In particular $W$ is positive semidefinite by positivity of the ambient defect and linear independence of its partial fractions.

The invertible operator $F=T_{p/d}=\prod_j(I+(c_j-b)R)$ has inverse $T_a$, and $T_e=\sqrt y\,F^{-1}R^n$. Adjoint invariance of $K$ gives
$$
 F^{-1}\bigl(I+yR^n(R^*)^n\bigr)F^{-*}=I-VWV^*.
$$
The right side is strictly positive with bounded inverse. Its Fredholm determinant is $\det(I-WG)$, and conjugating back multiplies that determinant by $\det(FF^*)$.

To compute the latter factor, compress $R$ to increasing finite-dimensional projections tending strongly to the identity. Denote the compressions by $R_m$ and form $F_m$ by the same polynomial. Then $R_m\to R$ in Hilbert–Schmidt norm and $\Re R_m\to\Re R$ in trace norm, with $\operatorname{Tr}\Re R=L$. In $F_mF_m^*-I$ the linear term is $2\sum_j(c_j-b)\Re R_m$, because the sum is real. All higher terms converge in trace norm by the Hilbert–Schmidt product inequality. Thus $\det(F_mF_m^*)\to\det(FF^*)$. In finite dimension take the squared modulus of $\prod_j\det(I+(c_j-b)R_m)$. The linear trace exponent combines to $2\sum_j(c_j-b)\operatorname{Tr}\Re R_m$. In the limit it cancels the exponential from
$$
 \det{}_2(I+tR)=e^{-t L}\frac{\xi(1+b+t)}{\xi(1+b)} .
$$
The remaining product is the one in the formula.

For $n\ge2$ the arithmetic calculation of the singular trace requires just one real integration,
$$
 U_n=\operatorname{Tr}|R^n|^{2/n}
   =\frac{\sin(\pi/n)}{\pi n}\int_0^\infty
         \log J_n(y)\,\frac{dy}{y^{1+1/n}}.
$$
Apply the scalar integral to each squared singular value and sum by Tonelli's theorem. Along the dyadic powers these traces decrease to $\sum_\rho|b+\rho|^{-2}$, counting multiplicity. Reaching $L/(b+1/2)$ in this limit would force the horizontal generator $D$ to vanish. [Singular trace bounds and their limit](full_dilation_spectrum.md#a-prime-only-upper-bound-on-the-displacement)

### A certified second power

At $b=15$ the first two traces are
$$
 U_1=0.03689809798820141885\ldots,\qquad
 0.03676809898361567997236<U_2<0.03676809898361567997237.
$$
Thus the first doubling removes $0.0001299990\ldots$ from the upper bound. The [standalone verifier](certify_hardy_u2.py) uses Python with python-flint 0.8.0. It evaluates 1,345 two-by-two determinants with 320-bit ball arithmetic. Each zeta value comes from the Euler product over primes through 4096 with absolute tail at most $4096^{1-\sigma}/(\sigma-1)$ at real part $\sigma$. For $\sigma>256$ the constant term alone has error below $2^{-255}$. For example, at $y=272^2$ the nodes are $17\pm8i$, and $J_2(y)=5.2799938352441587892\ldots$.

For the quadrature set $t=\log y$, $f(t)=\log J_2(e^t)$. Under the Fourier convention $e^{-i\omega t}$, a single eigenvalue $\lambda$ of $R^2(R^*)^2$ contributes
$$
 \int_{\mathbb R} e^{-t/2}\log(1+\lambda e^t)e^{-i\omega t}\,dt
   =\frac{\pi\lambda^{1/2+i\omega}}{(1/2+i\omega)\cosh(\pi\omega)}.
$$
Substitution and one integration by parts give this identity. Poisson summation on each such term bounds the error of the full lattice sum relative to $U_2$ by $4/(e^{2\pi^2/h}-1)$ at spacing $h$. The sum of the individual error bounds is finite since $U_2=\sum\sqrt\lambda$. The program uses $h=1/4$ on $[-96,240]$. On the left, $f(t)\le e^t/b^2$ since $\|R\|\le1/b$ and the [first-power trace](dilation_quotient.md#euler-matrices-with-a-certified-truncation-bound) is below one. On the right, put $r=e^{t/4}\ge16$. The correction determinant is at most one and $|c|\le2r$. The gamma integral gives $|\Gamma((1+c)/2)|\le2(2r)^{2r}$ by splitting at 1 and rounding the real argument up. Together with $|\zeta(1+c)|<2$ and $\xi(16)>1$ this gives $f(t)\le16r\log(2r)$. Summing both geometric tails with weight $h e^{-t/2}/(2\pi)$ bounds their contributions by $1.9\cdot10^{-24}$ and $5.4\cdot10^{-24}$.

### Why finite powers have excess trace

Two distinct certified critical-line ordinates $0<\gamma_1<\gamma_2$ already give a positive lower bound on the excess at every power. Write $r_j=|\alpha+i\gamma_j|^{-1}$ with $\alpha=b+1/2$, $q=r_2/r_1$, and $\kappa=1/(\gamma_2-\gamma_1)$. Then
$$
 n\left(U_n-\sum_\rho |b+\rho|^{-2}\right)
 \ \ge\ (r_1^2-r_2^2)\log\bigl(1+\kappa^2(1-q^n)^2\bigr).
$$
In particular even perfect alignment of all zeros with the line would leave an excess of at least order $1/n$.

Indeed the two normalized Hardy kernels at those zeros span an invariant plane for $R^*$. Their absolute inner product is $\eta=(1+(\gamma_2-\gamma_1)^2)^{-1/2}$, so $\eta/\sqrt{1-\eta^2}=\kappa$. In an orthonormal triangular basis the restriction of $(R^*)^n$ has diagonal entries $\lambda_j^n$ of moduli $r_j^n$ and off-diagonal entry of modulus $\kappa|\lambda_1^n-\lambda_2^n|$. Its larger singular value is $r_1^n t$ with $t^2\ge1+\kappa^2(1-q^n)^2$ by the first-row norm. Its smaller one is $r_2^n/t$ by the determinant. Use $e^v\ge1+v$ for both contributions to their $2/n$ power sum. The complementary block retains the other eigenvalues counted with multiplicity. The product of the largest $k$ singular values of the two diagonal blocks is bounded by that for the full operator. Indeed each mixed exterior-power block is a compression of the full $k$th exterior power. This product inequality bounds every positive power sum by log-majorization, including $2/n<1$. [Untwisted certification of the two ordinates](untwisted_cone.md)

## Cancellation at large powers

The correction determinant can be exponentially small in $n$, even in a range where the full determinant tends to one. This matters for estimates based on the Euler prefactor alone. Fix a radius parameter $x>0$ and set $y=x^n$. Then
$$
 \lim_{n\to\infty}\frac1n\log J_n(x^n)
 =\sum_\rho \log^+\frac{x}{|b+\rho|^2}
 =\frac1\pi\int_0^{2\pi}
       \log\left|\frac{\xi(1+b+\sqrt x\,e^{it})}{\xi(1+b)}\right|dt ,
$$
where $\log^+v=\max(0,\log v)$. For each singular value use the compact power limit and $n^{-1}\log(1+v^n)\le v$. The exterior-power bound and Carleman's inequality give the [summable majorant](full_dilation_spectrum.md#a-prime-only-upper-bound-on-the-displacement) needed to sum these limits. The second equality is Jensen's formula and the functional equation. It also holds when a zero lies on the circle by continuity.

The logarithm of the Euler prefactor divided by $n$ converges to
$$
 B_b(x)=\frac{2}{\pi}\int_0^{\sqrt{x-b^2}}
   \Re\frac{\xi'}{\xi}(1+iv)\log\frac{x}{b^2+v^2}\,dv
 \quad(x>b^2),
$$
and is zero in the limit for $x\le b^2$. Indeed the prefactor samples the angular mean of $2\log|\xi(1+\sqrt{b^2-z})/\xi(1+b)|$ on $|z|=x$. The square root has positive real part off the cut $[b^2,\infty)$, and the two boundary moduli agree by conjugation. Thus the samples converge by ordinary Riemann sums. Off the cut the function is harmonic. At $z=b^2+v^2$, $v>0$, its upper and lower normal derivatives have jump $2\Re(\xi'/\xi)(1+iv)/v$. The square-root singularity at $b^2$ has no point mass. The disk mean-value formula with this Laplacian gives the displayed integral. Its integrand is positive inside the interval, since each zero contributes $(1-\Re\rho)/|1+iv-\rho|^2$ to the real logarithmic derivative.

In particular, for $b^2<x<b^2+14^2$ the first limit is zero by the [untwisted first-zero certificate](first_zero_rouche.md). On this whole interval $B_b(x)>0$. The matrix correction therefore satisfies
$$
 \lim_{n\to\infty}\frac1n\log\det(I-WG)=-B_b(x)<0 .
$$
Any proof that uses the prefactor in this range must account for this cancellation at leading order.

## What accuracy would force prime isometry?

Put $\alpha=b+1/2$. The positive compact operator $P_b=\lim_n|R^n|^{1/n}$ exists in operator norm and has eigenvalues $|b+\rho|^{-1}$ with multiplicity. Its square is trace class. For $u>0$ set $x=1/2+\sqrt{\alpha^2+u}$ and define
$$
 E_b(u)=\frac u2\log\frac{\det(I+uP_b^2)}
             {[\xi(x)/\xi(1+b)]^2}.
$$
Then $E_b(u)$ increases to $\operatorname{Tr}(D^2)$, allowing $+\infty$. Thus strong agreement of the two determinants at large $u$ detects even one displaced pair at any fixed height. [Bhat and Bala, compact operator power limits](https://arxiv.org/abs/2408.16994)

To see the precision involved, group the zeros off the line into pairs $1/2\pm\delta+i\gamma$ with $\delta>0$, one pair for each unit of multiplicity and each sign of the ordinate. The centered Hadamard product for $\xi$ gives this pair's factor in the determinant ratio as
$$
 1+\frac{4\delta^2u}{|u+q|^2},\qquad q=\alpha^2-(\delta+i\gamma)^2.
$$
Indeed the numerator before taking the ratio is proportional to $[u+(\alpha+\delta)^2+\gamma^2][u+(\alpha-\delta)^2+\gamma^2]$, which exceeds $|u+q|^2$ by $4\delta^2u$. The factors agree at $u=0$. Zeros on the line cancel. Grouping both signs of $\gamma$ gives the real centered Hadamard factors and all products converge at fixed $u$. The contribution of this pair to $E_b(u)$ is
$$
 \frac12\int_0^{4\delta^2}
   \frac{u^2\,dt}{u^2+(2\Re q+t)u+|q|^2}
 \ \uparrow\ 2\delta^2 .
$$
Here $\Re q>0$. Monotone convergence over the pairs proves the limit.

There is an unconditional estimate for the relative error. Selberg's density bound $N(1/2+v,T)\ll T^{1-v/4}\log T$ gives $\sum_{|\gamma|\le T}\delta^2\ll T/\log T$ by integration against $2v\,dv$ and reflection. Each pair contributes at most $2\delta^2\min(1,u^2/\gamma^4)$ to $E_b(u)$. Splitting at $|\gamma|=\sqrt u$ and summing the dyadic tail gives $E_b(u)\ll_b\sqrt u/\log u$ as $u\to\infty$. The logarithm of the determinant ratio is therefore $O_b(1/(\sqrt u\log u))$. To force $D=0$, an upper bound of $o(1/u)$ along even one unbounded sequence would suffice. A single displaced pair already contributes a positive multiple of $1/u$. Obtaining this sharper estimate from the ordinary prime sums remains open. [Simonič, zero density near the critical line](https://arxiv.org/abs/1910.08274)
