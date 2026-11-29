# Möbius divisor estimates for the untwisted prime error

The [one-sided prime criterion](prime_sum_positivity.md#a-one-sided-integral-over-a-finite-interval-of-ordinary-primes) asks how much the sum of $\log p$ over primes $p\le t$ exceeds $t$ on $[X,2X\log X]$. The first estimate accounts for the main term using Möbius divisors up to $t^{2/3+o(1)}$, with root-mean-square error $O(\sqrt Y/\log^2 Y)$ on $[Y,2Y]$. For a smooth test, a second estimate expresses the entire fluctuation, to arbitrary inverse-power accuracy, using products of Möbius values at arguments much smaller than any fixed power of $X$. Both leave a signed remainder whose upper bound would imply the moment inequalities at every slope.

## Removing the short divisors from the ordinary prime integral

Write $M(z)=\sum_{d\le z}\mu(d)$, $\psi(t)=\sum_{n\le t}\Lambda(n)$ and $\theta(t)=\sum_{p\le t}\log p$. On a dyadic block $Y\le t\le2Y$, put $L=\log Y$ and
$$
 D_-=\lfloor Y^{2/3}/L^6\rfloor,\qquad
 D_+=\lfloor Y^{2/3}/L^2\rfloor .
$$
For every sufficiently large $Y$ there are at most four integer cutoffs $D_i\in[D_-,D_+]$ and weights $\omega_i\ge0$ summing to one, all fixed throughout the block, with the following property. Put
$$
 R_Y(t)=\sum_i\omega_i\sum_{2\le j\le t/D_i}(\log j)
                      [M(t/j)-M(D_i)] .
$$
Then
$$
 \left(\frac1Y\int_Y^{2Y}|\psi(t)-t-R_Y(t)|^2\,dt\right)^{1/2}
       \ll \frac{\sqrt Y}{(\log Y)^2}. \tag{A}
$$
Every divisor through $D_-$ is removed. Only $j\ll Y^{1/3}L^6$ occur in the remainder. Selecting the cutoffs requires three finite Möbius sums for each candidate integer and a convex hull in $\mathbb R^3$.

**Three exact moment identities.** Define
$$
 v_D=\left(\sum_{d\le D}\frac{\mu(d)}d,\quad
           \sum_{d\le D}\frac{\mu(d)\log d}d,\quad M(D)\right),
 \qquad v_*=(0,-1,-2).
$$
For every sufficiently large $T$, the convex hull of the vectors with
$$
 \lfloor T/(\log T)^2\rfloor\le D\le\lfloor T(\log T)^2\rfloor
$$
contains a Euclidean ball about $v_*$ of radius $c/(\sqrt T(1+\log T))$ for some $c>0$. In particular a convex combination of at most four vectors equals $v_*$ **exactly**. Indeed any combination of more than four in three dimensions has an affine dependence along which the weights can be adjusted until one vanishes. Solving the three linear moment conditions with nonnegative real weights summing to one gives the cutoffs using finite arithmetic data.

For a small example the three cutoffs $7,11,17$ suffice, with respective weights approximately $0.111301,0.273565,0.615134$. All three have $M(D)=-2$. To obtain exact weights, let $u_D$ be the first two coordinates of $v_D-v_*$. Normalize the three cyclic determinants $\det(u_{11},u_{17}),\det(u_{17},u_7),\det(u_7,u_{11})$ by their sum. Multiplied by $10^6$, they lie respectively in $(1.92,1.94),(4.73,4.76),(10.65,10.68)$, so the exact weights are positive. These enclosures follow by expanding $\log n=2\sum_{k\ge0}z^{2k+1}/(2k+1)$ at $z=(n-1)/(n+1)$ through $k=119$ and bounding the tail by $2z^{241}/[241(1-z^2)]$. The ball estimate supplies such cutoffs at arbitrarily large prescribed scales.

Here is the proof of the ball estimate. Let $K$ be the [positive theta kernel](liouville_correlations.md#where-the-ordinary-summatory-function-reaches-its-square-root-bias), with bilateral Laplace transform $\xi(s)$ in the convention $\int K(u)e^{-su}\,du$. For ordinary convolution put
$$
 K_1(u)=e^{-u}K(u),\qquad J_0=K*K_1*K_1,\qquad
 \widehat J_0(s)=\xi(s)\xi(1+s)^2 .
$$
Then $J_0>0$ and $J_0(u)\ll\exp[-c_0 e^{2|u|/3}]$ for some $c_0>0$. At least one of the three convolution arguments has modulus at least $|u|/3$. Its tail supremum and the other two $L^1$ norms give the bound.

For a real unit vector $(a,b,c)$ let $f(u)=(a,b,c)\cdot(v_{\lfloor e^u\rfloor}-v_*)$ on $u\ge0$, extended by zero on $u<0$. Its transform on $\Re s>1$ is
$$
 \widehat f(s)=\frac1s\left(\frac{a}{\zeta(1+s)}
   +b\frac{\zeta'(1+s)}{\zeta(1+s)^2}
   +\frac{c}{\zeta(s)}+b+2c\right).
$$
Multiplication by $\widehat J_0$ cancels all zeta denominators on $-7/4\le\Re s\le2$, which stops before the first trivial zero of $\zeta(s)$. The bracket vanishes at $0$ by the Laurent expansion at $1$ and $\zeta(0)=-1/2$. Shifting to $\Re s=-7/4$ gives $(J_0*f)(u)=O(e^{-7u/4})$ for $u\ge1$, uniformly in the direction. The gamma factors give exponential vertical decay after cancellation, and zeta and its derivative grow at most polynomially on this fixed strip.

To obtain a lower bound in every direction, choose one [simple ordinary zero certified by Euler moments](untwisted_cone.md#the-angular-bound-and-the-first-two-modes), $\rho=1/2+i\gamma$, and write $z=\rho-1$. Divide $\widehat J_0$ in turn by $s-\rho$, $s-z$, and $(s-z)^2$. Each quotient is the transform of a kernel bounded in modulus by $C_\rho J_0$. For the first, divide the transform of $K$ at its zero $\rho$. For the next two, divide one or both $K_1$ factors at their zero $z$. Each divided factor comes from the [one-sided primitive of the theta kernel](prime_sum_positivity.md#a-one-sided-integral-over-a-finite-interval-of-ordinary-primes) and is bounded by a constant times the undivided positive factor. Convolution with the other factors preserves the bound.

Put $Q(s)=\widehat J_0(s)\widehat f(s)$. Direct expansion gives
$$
 Q(\rho)=A c,\qquad Q(z)=B b,\qquad Q'(z)=B a+C b,
 \qquad A B\ne0 .
$$
Indeed at $s=\rho$ only $c/\zeta(s)$ has a pole. At $s=z$, $1/\zeta(1+s)$ starts with $1/[\zeta'(\rho)(s-z)]$ and its negative derivative starts with $1/[\zeta'(\rho)(s-z)^2]$. The factor $\widehat J_0$ has a double zero there, giving $B=\xi(z)\xi'(\rho)^2/[z\zeta'(\rho)]$. Here $\xi(z)$ and $\xi(1+\rho)$ are nonzero by the functional equation and absolute Euler convergence. The constants depend only on the chosen zero.

Shift each divided transform against $\widehat f$ as above. The respective residues are $Ac e^{\rho u}$, $Bb e^{zu}$ and $(Ba+(Bu+C)b)e^{zu}$, each with uniform error $O_\rho(e^{-7u/4})$. Since $(a,b,c)$ is a unit vector, at least one of their magnitudes is $\gg_\rho e^{-u/2}/(1+u)$. Indeed, the second controls $b$, the third then controls $a$ with loss at most $O(1+u)$, and the first controls $c$. Kernel domination now gives $(J_0*|f|)(u)\gg_\rho e^{-u/2}/(1+u)$. Combining this with the much smaller signed convolution gives the same lower bound separately for $J_0*[f]_+$ and $J_0*[f]_-$.

Take $u=\log T$ and truncate the kernel argument to $|v|\le2\log u$. The lost integral is $O_A(T^{-A})$ for every $A$, uniformly in the unit direction, since $|f(r)|\ll (1+r)^2+e^r$ on $r\ge0$ and the kernel tail saves $\exp(-c_0u^{4/3})$. The remaining cutoffs are precisely in the stated interval. Dividing by the mass of $J_0$ shows that the support function of the translated convex hull is at least $c/(\sqrt T(1+\log T))$ in every direction. Separation by a hyperplane proves the ball estimate.

**Application to the main term.** Take $T=Y^{2/3}/L^4$. The preceding cutoffs lie in $[D_-,D_+]$ for large $Y$. Put $a_d=\sum_{i:\,D_i\ge d}\omega_i$. Then $0\le a_d\le1$, and exact matching of $v_*$ gives, for every $t>0$,
$$
 \sum_{d\le D_+}a_d\mu(d)
 \left[\frac td\log\frac td-\frac td+\tfrac12\log(2\pi)\right]
 =t-\log(2\pi). \tag{B}
$$
The coefficients of the three moments here are $t(\log t-1),-t,\tfrac12\log(2\pi)$. It remains to compare the left side with the factorial in the exact identity $\psi(t)=\sum_{d\le t}\mu(d)\log(\lfloor t/d\rfloor!)$, which follows by Möbius inversion of $\log=1*\Lambda$.

**Bounding the factorial error.** Put $b(z)=1/2-\{z\}$. Stirling's formula gives, uniformly for the divisors in (B),
$$
 \log(\lfloor t/d\rfloor!)= (t/d)\log(t/d)-t/d+\tfrac12\log(2\pi)
               +b(t/d)\log(t/d)+O(d/Y).
$$
For any fixed coefficients $|h_d|\le1$ and $1\le H\le Y$ one has
$$
 \frac1Y\int_Y^{2Y}\left|\sum_{d\le H}h_db(t/d)\right|^2dt
 \ll H(1+H^2/Y). \tag{C}
$$
To check (C), take finite Fejér sums of the Fourier series for $b$. Its coefficient at nonzero frequency $n$ has magnitude $1/(2\pi|n|)$. At a reduced nonzero frequency $r/q$ in the combined sum, the coefficient is at most $(1+\log(H/q))/(2\pi|r|)$ since the denominators are $d=qm$ and the harmonics are $rm$. Distinct frequencies are at least $H^{-2}$ apart. A constant times $\operatorname{sinc}^2(\alpha(t-3Y/2))$, with $\operatorname{sinc}(z)=\sin(\pi z)/(\pi z)$ and $\alpha=1/(2\max(Y,H^2))$, majorizes the interval indicator. Its Fourier transform is supported in $[-\alpha,\alpha]$. Thus only identical frequencies survive the integral of the square, at cost $O(Y+H^2)$ times the sum of squared coefficients. This sum is $O(H)$ by summing first over $r\ne0$ and then over $q\le H$. Fatou's lemma removes the Fejér cutoff. [Montgomery and Vaughan on separated frequencies](https://doi.org/10.1112/jlms/s2-8.1.73)

Split $\log(t/d)=\log t-\log d$ and apply (C) twice with $H=D_+$. The root-mean-square error in replacing the weighted factorial sum by its smooth part in (B) is
$$
 \ll L\sqrt{H(1+H^2/Y)}+H^2/Y\ll\sqrt Y/L^2.
$$
The complement of the weighted factorial sum is exactly $R_Y(t)$, by interchanging $d>D_i$ and the integers $j\le t/d$ in the logarithm of the factorial. This proves (A).

**Effect on the one-sided test.** On successive dyadic blocks starting at $X$, write $R(t)=R_Y(t)$. The prime powers beyond the primes contribute
$\psi(t)-\theta(t)=\sqrt t+O(\sqrt t/\log^2 t)$ by the ordinary quantitative prime number theorem at $\sqrt t$ and Chebyshev's bound for powers of order at least three. The sign maps $[h]_\pm=\max(\pm h,0)$ are 1-Lipschitz. Cauchy–Schwarz in (A), including on the final partial block, now gives
$$
 \left|\int_{I_X}\left[\frac{\theta(t)-t}{\sqrt t}\right]_\pm\frac{dt}{t}
 -\int_{I_X}\left[\frac{R(t)}{\sqrt t}-1\right]_\pm\frac{dt}{t}\right|
 \ll\frac{\log\log X}{(\log X)^2}.
$$
The missing bound concerns only the one-sided integral of the long-divisor sum. [Quantitative prime number theorem](https://arxiv.org/abs/2204.01980)

There is also an [exact recursion for this remainder](mobius_cutoff_test.md#the-mellin-integral-and-the-recursion). Its integral uses the prime error only at smaller arguments. Every zeta-zero mode passes through with coefficient one. By allowing weights at primes and twice primes just above a hard cutoff, the same analysis gives a one-sided test involving only logarithmically many quotients per evaluation. [Short-interval Möbius test](mobius_cutoff_test.md)

## Recovering a fixed prime-counting window from smaller arguments

Choose the fixed nonnegative window $W(t)=b(\log t)$, where $b$ is the smooth density on $[-\log2,\log2]$ in the [compact prime test](prime_sum_positivity.md#choosing-a-window-that-detects-every-zero). Its Mellin transform is $B(s)=\int_0^\infty W(t)t^{s-1}dt$. We approximate the centered count
$$
 S(x)=\sum_n\Lambda(n)W(n/x)-xB(1).
$$
The window counts prime powers between $x/2$ and $2x$. Both its shape and its main term are independent of the factorization used below.

For a large $X$, set $L=\log X$ and keep the following choices fixed on $I_X=[X,2X\log X]$:
$$
 J=\lfloor c\sqrt{L/\log L}\rfloor,\qquad V=\exp(\sqrt{L\log L}),\qquad N=(4X\log X)^{1/J}.
$$
Here $c>0$ is a sufficiently small absolute constant. Apply the four-cutoff result with $T=2N(\log N)^2$. Put $a_d=\sum_{i:D_i\ge d}\omega_i$ and $U=\max_i D_i$. For large $X$, $a_d=1$ up through $N$, $0\le a_d\le1$, and $U\ll N(\log N)^4$. The polynomial
$$
 M_X(s)=\sum_{d\le U}a_d\mu(d)d^{-s}
$$
satisfies $M_X(1)=0$ and $M_X'(1)=1$ **exactly** by the first two moment identities. In particular $\zeta(s)M_X(s)$ extends holomorphically through $1$ with value $1$ there.

Write $d_j(r)$ for the number of ordered factorizations of $r$ into $j$ positive integers. Define
$$
 F_j(y)=\frac1j\sum_{r\le2y}d_j(r)\log r\,W(r/y),\qquad
 P_j(y)=\operatorname*{Res}_{s=1}
       \big[-y^s B(s)\zeta'(s)\zeta(s)^{j-1}\big].
$$
Here $P_j(y)$ is $y$ times a polynomial of degree at most $j$ in $\log y$. Its coefficients use the ordinary Laurent expansion at $1$ and derivatives of the fixed window transform. Set
$$
 H_X(x)=(-1)^{J-1}
 \sum_{\substack{d_1,\ldots,d_J\le U\\D=d_1\cdots d_J\ge x/V}}
           \left(\prod_{i=1}^J a_{d_i}\mu(d_i)\right)
           [F_J(x/D)-P_J(x/D)] .
$$
For every fixed $A>0$, uniformly in $x\in I_X$,
$$
 S(x)=H_X(x)+O_A(X^{-A}). \tag{D}
$$
Each retained $d_i$ lies in $[\sqrt U,U]$ for large $X$, with $\log U=(c^{-1}+o(1))\sqrt{L\log L}$. Each cofactor sum uses only $r\le2V$. Tuples with $D>2x$ are included because the residue term can survive even when the discrete cofactor sum vanishes. The arithmetic coefficients therefore require primes only up to $\exp(O(\sqrt{\log X\log\log X}))$. The number of tuples can still be large.

With $\Delta=\sup_\rho|\Re\rho-1/2|$, either sign gives the ordinary limit
$$
 \lim_{X\to\infty}\frac{\log\!\left(1+
   \displaystyle\int_{I_X}[H_X(x)/\sqrt x]_\pm\,\frac{dx}{x}\right)}
  {\log X}=\Delta. \tag{E}
$$
An upper bound $O_\epsilon(X^\epsilon)$ for one of the two integrals along a single unbounded sequence, for every $\epsilon>0$, would suffice for positivity at every fixed slope.

**The cofactor estimate.** Put $a_n'=6\log2/(\pi^2 n^2)$. The box convolutions defining $b$ give
$$
 B(s)=\prod_{n\ge1}\frac{\sinh(a_n's)}{a_n's},\qquad
 |B(\sigma+it)|\ll 2^{|\sigma|}e^{-b_0\sqrt{|t|}}
$$
with absolute $b_0>0$. Each factor costs at most $e^{a_n'|\sigma|}\min(1,(a_n'|t|)^{-1})$, and for large $|t|$ there are $\gg\sqrt{|t|}$ factors with $a_n'|t|\ge2$. The product converges locally uniformly and is nonzero when $\Re s>0$.

The inverse Mellin integral for $F_j(y)$ on $\Re s=2$ has integrand $-y^sB(s)\zeta'(s)\zeta(s)^{j-1}$. The factor $1/j$ in $F_j$ follows by differentiating $\zeta^j$. Moving to $\Re s=-h$ for $h\ge3$ crosses just the residue $P_j(y)$. It gives, for $1\le j\le J$,
$$
 |F_j(y)-P_j(y)|\le y^{-h}\exp\!\big(C(h+3)J\log(2+hJ)\big) \tag{F}
$$
with absolute $C$. Indeed the functional equation and Stirling's formula bound both $\zeta(-h+it)$ and $\zeta'(-h+it)$ by $C_1^{h+1}(2+h+|t|)^{h+2}$. The exponential from the sine in the functional equation combines with the gamma factor to cost at most $e^{h+1}$ by $|t|\arctan((1+h)/|t|)\le1+h$. A Cauchy circle of radius $1/2$ gives the derivative estimate. The remaining integral of $(2+h+|t|)^{(h+2)j}e^{-b_0\sqrt{|t|}}$ is bounded using the gamma integral after $v=\sqrt{|t|}$. Horizontal integrals vanish by vertical decay on each fixed strip.

**Cancellation of the polynomial terms.** The coefficients of $1-\zeta M_X$ vanish through $N$. Multiplication by $1-(1-\zeta M_X)^J$ therefore preserves the Dirichlet coefficients of $-\zeta'/\zeta$ through $N^J=4X\log X\ge2x$. The binomial expansion expresses the prime sum as
$$
 \sum_{j=1}^J(-1)^{j-1}\binom Jj
   \sum_{d_1,\ldots,d_j\le U}\left(\prod_i a_{d_i}\mu(d_i)\right) F_j(x/(d_1\cdots d_j)).
$$
The identity follows in the half-plane of absolute Euler convergence. [Heath-Brown, *Prime numbers in short intervals and a generalized Vaughan identity*](https://doi.org/10.4153/CJM-1982-095-9)

For each $j$ the inner sum with $F_j$ replaced by $P_j$ is exactly $xB(1)$. Move the finite sum inside the residue. Its integrand is $x^s B(s)(-\zeta'/\zeta)(s)(\zeta(s)M_X(s))^j$. The last factor has value one at $s=1$, while $-\zeta'/\zeta$ has residue one there. Since the signed binomial coefficients sum to one, the centered prime sum equals the expansion with $F_j-P_j$ at every cofactor. This is where the exact moment conditions allow a fixed nonnegative window.

In (F) take $h=\lceil(2A+12)L/\log V\rceil$. For fixed $A$ and large $X$, the exponent $C(h+3)J\log(2+hJ)$ is at most $h\log V/2$ by choosing $c$ sufficiently small independently of $A$. Thus each tuple with $x/D>V$ costs $O_A(X^{-A-6})$. Counting binomial weights costs at most $2^J U^J=X^{1+o(1)}$. Also
$$
 \log(x/U^{J-1})\ge (c^{-1}-O(c)+o(1))\sqrt{L\log L}.
$$
This follows from $U\ll N(\log N)^4$ and $N^J=4X\log X$. Hence $x/U^{J-1}>V$, suppressing every term with $j<J$. For a surviving $J$-tuple, each $d_i\ge x/(VU^{J-1})\ge\sqrt U$ after decreasing $c$ if necessary. This proves (D).

**Detection of each zero.** The ordinary explicit formula gives
$$
 S(x)/\sqrt x=Z(\log x)+O(x^{-3/2}),\qquad
 Z(u)=-\sum_\rho B(\rho)e^{(\rho-1/2)u}.
$$
Indeed the shifted line $\Re s=-1$ crosses the pole main term and the nontrivial zeros. The integral there is absolutely bounded after extracting $x^{-1}$. The decay of $B$ and the zero count give $|Z(u)|\ll e^{\Delta|u|}$. They also justify convolution of the series term by term on the real line. As in the [one-sided prime criterion](prime_sum_positivity.md#a-one-sided-integral-over-a-finite-interval-of-ordinary-primes), convolution with $k(v)=e^{-v/2}K(v)$ gives zero. The dominated primitive $k_m$ for a fixed zero $\rho$ of multiplicity $m$ gives $-B(\rho)\xi^{(m)}(\rho)e^{(\rho-1/2)u}/(m-1)!$, with nonzero coefficient. Thus for $\delta=\Re\rho-1/2\ge0$ both signs have $k$-average $\gg_\rho e^{\delta u}$. Truncating at $|v|\le\tfrac12\log u$ and taking $u-\tfrac12\log u=\log X$ places the mass inside $I_X$ with an exponentially small tail, exactly as in that criterion. Equation (D) transfers the result to $H_X$. The upper bound for $Z$ and the supremum over fixed zeros give (E).

### Which Möbius products still require cancellation

Within (D) there is an unconditional absolute bound on tuples with matching prime exponents. Let $q=(\log U)^2$. For a collection of factors, write $K$ for the product of the primes $p>q$ occurring to odd total exponent in that collection. Fix $0\le a\le1$ and $b\ge0$. Retain all tuples for which it is possible to omit at most $aJ$ coordinates and have $K\le X^{2b}$ on the remaining coordinates. Their total absolute contribution to $H_X(x)$ is at most
$$
 X^{1/2+a/2+b+o(1)}\quad(x\in I_X). \tag{G}
$$
For example, with $a=b=0$ this includes every tuple in which every prime above $q$ occurs an even number of times across the factors. Such tuples are already of subpower size after normalization by $\sqrt x$, even when their individual factors contain large primes.

To count them, discard terms where a Möbius factor is zero. For a fixed set of $h\le aJ$ omitted coordinates there are at most $U^h$ choices for those squarefree integers. Write $j=J-h$ and fix $1/2<\sigma<1$. For the remaining coordinates multiply the count by the majorant $U^{j\sigma}(\prod d_i)^{-\sigma} X^b K^{-1/2}$. Upon extending the resulting sum over all squarefree coordinates, the Euler product for primes $p\le q$ costs $\exp(O_\sigma(J q^{1-\sigma}))=X^{o(1)}$. For $p>q$ its factor is
$$
 \sum_{k\ {\rm even}}\binom jk p^{-k\sigma}
 +p^{-1/2}\sum_{k\ {\rm odd}}\binom jk p^{-k\sigma}
 \le \exp(j^2p^{-2\sigma}/2)(1+jp^{-\sigma-1/2}).
$$
The bound follows from the series for $\cosh$ and $\sinh$. Both resulting prime series converge, so these factors cost $\exp(O_\sigma(J^2+J))=X^{o(1)}$. There are at most $2^J$ choices of omitted coordinates. The cofactor weights cost $X^{o(1)}$ too. The discrete sum uses $\sum_{r\le2V}d_J(r)\le(2V)^2\zeta(2)^J$, and $|P_J(y)|\ll C_2^J(1+V)^2$ for $0<y\le V$ by a residue circle of radius $1/4$ about $1$. The remaining bound is $X^{\sigma+a(1-\sigma)+b+o(1)}$. Let $\sigma$ decrease to $1/2$.

If there is a zero with displacement $\delta>0$, choose $a/2+b<\delta$. By (E) and its per-zero lower bound, the complementary tuples still force both signs to have integrated normalized size at least $X^{\delta-o(1)}$ on every sufficiently large $I_X$. Bounding the signed contribution from these tuples is the remaining arithmetic step.

### Bounds for arbitrary families of parity classes

Let $A_K(x)$ be the signed contribution to $H_X(x)$ from tuples with large-prime parity product $K$, as defined above (G). For every family $\mathcal F$ of at most $X^\eta$ such products,
$$
 \sum_K\sup_{x\in I_X}|A_K(x)|^2\le X^{1+o(1)},\qquad
 \sum_{K\in\mathcal F}\sup_{x\in I_X}|A_K(x)|
 \le X^{1/2+\eta/2+o(1)}. \tag{H}
$$
The family may contain products of any size. To see this, let $N_K$ count all ordered squarefree $J$-tuples of factors at most $U$ having product of odd-exponent primes above $q$ equal to $K$. The uniform cofactor bound in (G) gives $\sup|A_K|\le X^{o(1)}N_K$. A pair counted by $\sum_K N_K^2$ has even total exponent at every $p>q$. More generally, for fixed $r\ge1$, the number of $2rJ$-tuples with this property is at most
$$
 U^{2rJ\sigma}\exp\!\left(O_{\sigma,r}(Jq^{1-\sigma}+J^2)\right)
 \le X^{2r\sigma+o_r(1)}\qquad(1/2<\sigma<1).
$$
This is the Euler count in (G) with $2rJ$ slots and only even exponents above $q$. Letting $\sigma$ decrease to $1/2$ gives $X^{r+o_r(1)}$. Taking $r=1$ and applying Cauchy–Schwarz proves (H).

Give each prime $q<p\le U$ an independent uniform sign $\varepsilon_p$, and put $H_\varepsilon(x)=\sum_K A_K(x)\prod_{p\mid K}\varepsilon_p$. For every fixed positive integer $r$,
$$
 \mathbb E_\varepsilon\sup_{x\in I_X}|H_\varepsilon(x)|^{2r}
 \le X^{r+o_r(1)}. \tag{I}
$$
At fixed $x$, expansion of the moment retains exactly the terms with even total exponent at all large primes. Bounding each retained weight by $X^{o_r(1)}$ gives the preceding $2rJ$-tuple count. The GRH proof likewise expands a squared sum and isolates matching square classes in `sum_sq_gaussianTheta_jacobiSym_le`. Here independent signs give exact orthogonality for the ordinary Möbius coefficients. [Matching-square argument in the GRH source](../../lean/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean#L9)

For the supremum, first include every $D$ in the $J$-tuple sum. The terms added at $x/D>V$ have total absolute weight $O_B(X^{-B})$ for each fixed $B$, uniformly in $x$ and the signs, by (F). The resulting sum $h(u)$ is smooth in $u=\log x$. Its derivative satisfies the same pointwise moment bound. For $y=x/D\le V$, the discrete cofactor derivative uses the bounded function $-tW'(t)$, and differentiating the residue inserts a bounded factor $s$ on the same circle. For $y>V$, the extra $s$ in the shifted Mellin integral raises the polynomial degree in (F) by one, giving the same inverse-power bound. On any interval of length between $1/2$ and $1$, the one-dimensional trace bound applied to $h^r$, followed by Young's inequality, gives
$$
 \sup |h|^{2r}\ll_r\int (|h|^{2r}+|h'|^{2r})\,du .
$$
Sum over $O(\log\log X)$ such intervals covering $\log I_X$ and take expectations to obtain (I). [Sobolev trace in the GRH source](../../lean/src/Lib/General/Analysis/ZpowSum.lean#L13) · [Its use in the real-place estimate](../../lean/src/New/RealPlace/SobolevCell.lean#L46)

For fixed $\epsilon,B>0$, Markov's inequality with $2r\epsilon>B$ shows that the fraction of assignments exceeding $X^{1/2+\epsilon}$ anywhere on $I_X$ is $O_{\epsilon,B}(X^{-B})$. The ordinary $H_X$ uses the prescribed assignment $\varepsilon_p=+1$ at every prime. Its mass $2^{-\#\{q<p\le U\}}$ is smaller than every fixed inverse power of $X$, so the exceptional-fraction bound leaves its size open.
