# An all-degree positivity cone from the untwisted Euler product

At the Euler point $s_0=16$, set $w=(s_0-1/2)^2=961/4$. For the [zeta moments](prime_moment_operator.md#1-moments-evaluated-from-prime-powers) $b_n=w^n p_{n+1}(w)$, let $d_{n,j}=\sum_{\ell=0}^j(-1)^\ell\binom j\ell b_{n+\ell}$. Then
$$
d_{n,j}>0\qquad(n\ge0,\quad 0\le j\le 2(n+1)).
$$
The arithmetic data for the proof are 32 derivatives of the ordinary completed Euler product. They are enclosed using 604 prime powers through 4096, a bound on the omitted tail, and the gamma factor. The analytic inputs are the functional equation, genus-zero product and classical critical strip. No Dirichlet characters, verified zero heights or conjectural prime-error estimate enter. The restriction on $j$ matters. The second part of the note shows how a hypothetical off-line zero would force negative differences near a specific slope.

## The angular bound and the first two modes

For a nontrivial zero $\rho=1/2+\delta+it$ of positive ordinate, put
$$
y=\frac{w}{w+(t-i\delta)^2}.
$$
Use one entry for each unit of analytic order. This multiset is closed under conjugation by reflection in the critical line, and accumulates only at zero. The real interval $(0,1)$ in the $s$-plane contains no zeta zeros by the alternating eta series. Thus real entries $y$ are in $(0,1)$ and correspond to critical-line zeros. The genus-zero product gives the absolutely convergent identities
$$
S_k:=w b_{k-1}=\sum_y y^k,\qquad
w d_{p-1,j}=\sum_y y^p(1-y)^j,\qquad p=n+1 .
$$
Write $\theta=\arg y$. Since $|\delta|\le 1/2$ and $w-1/4=240$,
$$
|\theta|\le |\tan\theta|\le\frac{t}{240+t^2}\le\frac1{2\sqrt{240}}<\frac1{30}.
$$
In particular every $\Re y^k$ is positive for $1\le k\le32$. This leaves room to bound individual modes directly from the Euler moments.

Suppose some simple real entries have been isolated. Subtract their power sums and denote the remaining sums by $B_k$. A largest remaining modulus $a$ exists whenever $B_1>0$. For $2\le k\le32$, the cosine decreases on $[0,k/30]$, so $\Re y^k\le |y|\Re y^{k-1}$ and $a\ge B_k/B_{k-1}$. If $a>L$ and
$$
B_q<2(1-q^2/1800)L^q,
$$
there is exactly one entry of largest modulus, and it is positive real and simple. A conjugate pair or a repeated real entry at that modulus would alone contribute at least $2a^q\cos(q/30)$, and all remaining real parts are positive. Once this entry is known to be real, $a^m\le B_m$ gives an upper bound.

The interval checks below verify $B_k>L B_{k-1}$, the displayed inequality at $q$, and $B_m<U^m$. Before the second row, subtract $[L_1^i,U_1^i]$ from the enclosure for each $S_i$.

| Entry | $L$ | $U$ | $k$ | $q$ | $m$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $a_1$ | 0.5459722 | 0.5459726 | 32 | 3 | 32 |
| $a_2$ | 0.3477 | 0.353 | 15 | 4 | 16 |

After removing both entries, the sixth-power bound gives
$$
\sum_{\rm rest}|y|^6\le
\frac{S_6-a_1^6-a_2^6}{1-36/1800}<R^6,\qquad R=0.302 .
$$
Consequently each remaining $|y|<R$. The two extracted modes are the first two positive ordinates. Indeed $|w+(t-i\delta)^2|\le w+t^2+\delta^2$ places every remaining ordinate above $\sqrt{w(1/R-1)-1/4}>23$. Substitution of $a_1,a_2$ in $\sqrt{w(1/a-1)}$ puts the first ordinate in $(14.134723,14.134735)$ and the second in $(20.984,21.231)$. Both are simple. These are consequences of the input intervals.

## Why the signs persist at every degree

Write $r=|y|$ for a remaining entry. The arguments of $y$ and $1-y$ have opposite signs, and
$$
|\arg(1-y)|\le \frac{r|\sin\theta|}{1-r\cos\theta}
\le\frac{R}{1-R}|\theta|<\tfrac12|\theta|
$$
for $\theta\ne0$ (both arguments vanish for real $y$). If $p\le44$ and $j\le2p$, then $|p\arg y+j\arg(1-y)|<44/30<\pi/2$, with the non-strict bound $44/30$ also sufficient. Thus every remaining term has positive real part. Both extracted terms are positive.

For $p\ge45$ put $\kappa=1-1/1800$ and $g(r)=\sqrt{1-2\kappa r+r^2}$. We have $|1-y|\le g(r)$ and $g(R)<G=0.699$. On $(0,R]$,
$$
-\frac{g'(r)}{g(r)}=\frac{\kappa-r}{1-2\kappa r+r^2}\le\frac1{1-r}.
$$
Hence $r^{p-6}g(r)^j$ is nondecreasing when $j\le2p$, since $45(1-3R)\ge6(1-R)$. The entire remaining sum then satisfies
$$
\left|\sum_{\rm rest}y^p(1-y)^j\right|
 \le R^{p-6}G^j\sum_{\rm rest}|y|^6 < R^pG^j .
$$
The second real mode alone exceeds this bound. At slope zero this follows from $a_2>R$. At slope two, $a(1-a)^2$ decreases for $a>1/3$, and $U_2(1-U_2)^2=0.147768977>RG^2=0.147557502$. The logarithm of $a_2(1-a_2)^c/(RG^c)$ is affine in $c$, so both endpoints give the inequality throughout $0\le c\le2$. Taking $c=j/p$ proves strict positivity at all remaining degrees.

Run the certificate from the repository root with

```sh
python3 -I research/09_prime_only_spectral_numerics/certify_euler_moments.py --untwisted-cone
```

The program uses outward-rounded Euler and gamma enclosures and exact rational comparisons for the two isolations and the sixth-power bound. Its default invocation reproduces the separate twelve-moment quadrature certificate. [Certificate source](certify_euler_moments.py)

## A weaker conclusion at every slope

For every fixed real $c\ge0$, the differences $d_{p-1,\lfloor cp\rfloor}$ are positive for infinitely many $p$, with bounded gaps between such $p$. Any **finite** list of slopes has a common sequence with this property. This explains why even recurring positive observations on many rays cannot establish eventual positivity throughout all cones.

For each chosen $c$, put $z_y=y\exp(c\operatorname{Log}(1-y))$, using the principal logarithm. We have $|y|<0.546$ from the two isolations and the tail bound above, so $\Re(1-y)>0$. The maximum $D_c=\max_y|z_y|>0$ is attained at finitely many entries and every other modulus is bounded by $D_c'<D_c$. The summand is
$$
y^p(1-y)^{\lfloor cp\rfloor}=z_y^p(1-y)^{-\{cp\}} .
$$
For all maximizing entries at all the chosen slopes, there are arbitrarily large $p$ with the phases $(z_y/|z_y|)^p$ simultaneously close to $1$. These returns have bounded gaps because every forward orbit of the generating rotation is dense in the compact closure of its powers. Finitely many backwards translates of the return neighborhood therefore cover that closure. Since $0\le\{cp\}\le1$ and $|\arg(1-y)|<\pi/2$, the normalized maximizing terms then have real parts bounded below by a positive constant. The other terms sum to $O((D_c')^{p-1})$, using $\sum_y|z_y|<\infty$ and boundedness of $(1-y)^{-\{cp\}}$. The maximizing terms give strict positivity on all sufficiently large returns.

## Which slopes would detect an off-line zero?

For a hypothetical off-line zeta zero $\rho$, its transformed value $y$ is nonreal. Define
$$
c_\rho=\frac{|1-y|}{|y|}=\frac{|\rho-1/2|^2}{w}.
$$
In every open neighborhood of $c_\rho$ there is a rational slope $a/b>0$ and a fixed pair of integer offsets on which infinitely many $d_{n,j}$ are negative, with $j/(n+1)\to a/b$. In particular, eventual positivity throughout a cone of slope $C>0$ rules out an off-line zero with $|\rho-1/2|^2\le w C$.

To see this, the maximum of $x(1-x)^c$ on $[0,1]$ is $c^c/(1+c)^{1+c}$. At $c=c_\rho$ the ratio of $|y||1-y|^c$ to that maximum is $(|y|+|1-y|)^{1+c}>1$. This strict inequality holds on an open interval. Choose $c=a/b$ there, with $a,b$ positive integers, and put $h(v)=v^b(1-v)^a$. Then $D=\max_v|h(v)|$, over the transformed zero multiset, exceeds $\max_{[0,1]} h$. All points attaining $D$ are nonreal. They form a finite set, and the other moduli are bounded by $D'<D$, since $h(v)\to0$ as $v\to0$.

Choose a real polynomial $P$ which equals $-1$ at every maximizing point and is strictly positive on $[0,1]$. For instance, take $P(x)=K\prod_\alpha (x-\alpha)(x-\bar\alpha)-1$ over one member of each distinct maximizing conjugate pair, with $K$ large. For sufficiently large fixed $m$, all degree-$m$ Bernstein coefficients of $P$ are positive. For the monomial $x^\ell$ they are $(r)_\ell/(m)_\ell$, using falling factorials, which converge uniformly in $0\le r\le m$ to $(r/m)^\ell$. Strict positivity of $P$ then gives the assertion.

There is an unbounded sequence of integers $k$ for which all the finitely many phases $(h(\alpha)/D)^k$ tend to $1$, by simultaneous approximation. On this sequence $D^{-k}\sum_v h(v)^k P(v)$ tends to the negative of the total multiplicity of the maximizing points. The remaining terms have sum $O((D')^{k-1})$ because $\sum_v|h(v)|<\infty$. But the Bernstein expansion writes the unnormalized sum as a positive linear combination of $w d_{bk+r-1,ak+m-r}$, $0\le r\le m$. At least one fixed $r$ therefore gives negative differences infinitely often. At the boundary $c_\rho=C$ one can choose $a/b<C$ by the same strict inequality.

This localization explains the limitation of a finite cone. At $w=961/4$, a proof for every fixed $C$ would exclude an off-line zero at any finite height. The 32-moment argument controls the cone above. It gives no bound uniform over the additional modes needed at arbitrarily large slopes.
