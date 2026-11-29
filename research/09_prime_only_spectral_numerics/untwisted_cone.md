# An all-degree positivity cone from the untwisted Euler product

At the Euler point $s_0=16$, set $w=(s_0-1/2)^2=961/4$. For the [zeta moments](prime_moment_operator.md#1-moments-evaluated-from-prime-powers) $b_n=w^n p_{n+1}(w)$, let $d_{n,j}=\sum_{\ell=0}^j(-1)^\ell\binom j\ell b_{n+\ell}$. Then
$$
d_{n,j}>0\qquad(n\ge0,\quad 0\le j\le 55(n+1)).
$$
At slope two, 32 enclosed moments suffice to isolate two simple real modes. To reach slope fifty-five, the [Euler interpolation argument](#extending-the-cone-to-slope-fifty-five) locates 37 critical-line sign changes using only ordinary Euler products at real arguments. One further power-sum comparison bounds every possible off-line contribution. Both proofs use the gamma factor, functional equation, genus-zero product and classical critical strip. Neither uses Dirichlet characters, a table of zero heights or a square-root estimate for the prime remainder.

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

<a id="extending-the-cone-to-slope-forty"></a>

## Extending the cone to slope fifty-five

Write $F(v)=\xi(1/2+\sqrt v)$. We first find sign changes of the real function $F(-t^2)$, then use one Euler moment to bound the combined contribution of every possible off-line zero. Both calculations start with ordinary prime powers.

### From real Euler products to critical-line signs

Interpolate $F$ at the 521 points $v_i=(s_i-1/2)^2$, where $s_i=96+i/5$ for $0\le i\le520$. At each point the logarithm of the zeta factor is enclosed by
$$
0\le \log\zeta(s_i)-\sum_{p^m\le N}\frac{(p^m)^{-s_i}}{m}
\le \frac{N^{1-s_i}}{s_i-1},\qquad N=32768.
$$
This bound majorizes the omitted terms by the sum of $n^{-s_i}$ over all integers $n>N$. The 3,590 retained prime powers are the same at every node.

The interpolation error can be bounded throughout the desired interval before searching for a sign. The genus-zero product gives $F(w+z)/F(w)=\prod_y(1+yz/w)$. Every real factor and every conjugate pair has nonnegative coefficients, since $\Re y>0$. Hence $|F(v)|\le F(w+|v-w|)$. On $|v|=B=516^2$ this is at most $\xi(520)<520^2\,259!/3^{260}$, by monotonicity on $[w,\infty)$ and the Euler and gamma factors at $520$.

Let $T=100$, $\omega(v)=\prod_i(v-v_i)$ and $P$ be the Lagrange interpolant at the exact samples. Use $T$ as the reference height. For $0\le t\le H=117$, multiply the interpolation identity by the positive factor $|\omega(-T^2)/\omega(-t^2)|$. The scaled interpolant and its error bound are
$$
\begin{aligned}
\frac{|\omega(-T^2)|}{|\omega(-t^2)|}P(-t^2)
 &=\sum_i (-1)^i A_i\frac{v_i+T^2}{v_i+t^2},&
 A_i&= F(v_i)\prod_{k\ne i}\frac{v_k+T^2}{|v_k-v_i|},\\
\frac{|\omega(-T^2)|}{|\omega(-t^2)|}|F(-t^2)-P(-t^2)|
 &\le \frac{520^2\,259!}{3^{260}}\frac{B}{B-H^2}
          \prod_i\frac{T^2+v_i}{B-v_i}<10^{-65}.
\end{aligned}
$$
The second line follows by integrating $F(z)\omega(-t^2)/[(z+t^2)\omega(z)]$ on the circle. The alternating signs in the first line matter. The verifier encloses each signed coefficient and the whole sum before using its sign.

For the gamma factor only ten starting values $\Gamma(x)$ with $x=1,1.1,\ldots,1.9$ are needed. At $L=2048$, expansion of $e^{L-u}$ in the lower incomplete gamma integral, or integration by parts, gives
$$
\int_0^L u^{x-1}e^{-u}\,du
=L^x e^{-L}\sum_{j\ge0}\frac{L^j}{x(x+1)\cdots(x+j)} .
$$
After term 6500 the ratios are below $1/2$. The integral from $L$ to infinity is at most $(L+1)e^{-L}$. The gamma recurrence gives all other sample values. For each retained prime power $q=p^m$, the verifier starts at $q^{-96}/m$ and advances by $q^{-1/5}$ on a grid of spacing $10^{-550}$. Rounding the ratio and the products down costs less than 16 grid units per term at any node, since $q^{-1/5}<7/8$ and each step adds at most two units to $7/8$ of the preceding error. [Incomplete gamma series](https://dlmf.nist.gov/8.7#E1)

The integer mesh from 0 to 100 gives 29 disjoint intervals with opposite endpoint signs. Continuing in steps of $1/4$ to 117 gives eight more. Every endpoint has a certified nonzero sign. Bisection narrows each interval using the same bounds. Each bracket supplies one critical-line zero. The argument below needs neither an assumption about its multiplicity nor an assumption that the brackets exhaust the zeros.

### Bounding all the unobserved off-line contributions

From each bracket select one real mode $a_i=w/(w+t_i^2)$ and remove one copy. Put $k=16$ and $B_k=S_k-\sum_i a_i^k$. The original moment procedure at $s=16$, with cutoff 4096, encloses $S_k$. Use the lower endpoint of each $a_i$ to bound $B_k$ above. With $R=0.01695$, the two comparisons are
$$
 B_k<(1-k^2/1800)(0.019)^k,\qquad
 B_k<2(1-k^2/(2\cdot100^2)) R^k .
$$
The first implies that every residual modulus is below $0.019$, because each term has real part at least $(1-k^2/1800)|y|^k$. For $r=|y|$, the triangle inequality in the defining denominator gives $t^2\ge w(1/r-1)-1/4$. Thus all residual ordinates exceed 100. Now $|\arg y|\le1/t$ by the critical strip. Each nonreal residual mode comes with its conjugate, so the second comparison gives both
$$
 |y|<R\quad(y\notin\mathbb R),\qquad
 \sum_{y\notin\mathbb R}|y|^{16}<2R^{16}.
$$
In particular every possible nonreal mode has ordinate above $117.5$, since $w(1/R-1)-1/4>(117.5)^2$. The budget and the parity of the mesh sign changes also show that the 37 real zeros through height 117 are simple and exhaustive. This gives an [exact mean square of ordinary prime powers](gaussian_prime_pairs.md#an-exact-prime-mean-square-on-the-band-from-1-to-117). Additional real modes contribute positively for all $p,j$.

Set $G=0.983051$ and $c=j/p$. Two of the real modes have brackets contained in $[0.018051192,0.018051212]$ and $[0.017467248,0.017485718]$. For each of them the endpoints $L,U$ satisfy $L>R$ and $L(1-U)^{55}>RG^{55}$. Affine interpolation in the logarithm gives $a_i(1-a_i)^c>RG^c$ for every $0\le c\le55$. We show that these two modes suffice whenever the individual off-line terms might have negative real part.

**Small degrees.** Write $\theta=\arg y$, $\psi=\arg(1-y)$ for a nonreal mode. The arguments have opposite signs, $|\theta|<1/117$, and $|\psi|\le r|\theta|/(1-r)$. Since $55R/(1-R)<1$, the combined angle has magnitude at most $p|\theta|$. This suffices for $p\le170$. For $52\le c\le55$ there is additional cancellation. Here $|1-y|<1$ gives $|\psi|\ge r\sin|\theta|\ge0.99r|\theta|$. The ordinate bound gives $|\theta|\le\sqrt r/\sqrt{w-(w+1/4)R}<\sqrt r/15$. Consequently
$$
 |p\theta+j\psi|\le \frac p{15}\sqrt r(1-51r)
 \le \frac{2p}{45\sqrt{153}} < \frac\pi2 \qquad(p\le330).
$$
All off-line terms in these ranges have positive real part.

**Large degrees.** Put $\kappa=1-1/(2\cdot117^2)$ and $g(r)=\sqrt{1-2\kappa r+r^2}$. Then $|1-y|\le g(r)$ and $g(R)<G$. As in the slope-two proof, $-g'(r)/g(r)\le1/(1-r)$. Therefore $r^{p-k}g(r)^j$ is nondecreasing up to $R$ whenever $p[1-(1+c)R]\ge k(1-R)$. This holds for $c\le52$ and $p\ge170$, and for $c\le55$ and $p\ge330$. The total modulus from nonreal modes is then strictly below $2R^pG^j$. The two real modes each exceed $R^pG^j$. Together the small- and large-degree estimates cover every $p\ge1$ and $0\le j\le55p$.

Run the [Euler interpolation certificate](certify_interpolated_cone.py) from the repository root with

```sh
python3 research/09_prime_only_spectral_numerics/certify_interpolated_cone.py
```

## How far a direct prime cutoff must grow

Replacing the prime sum by a partial sum at each degree can reverse the sign even at $j=1$. To quantify this, replace $\log\zeta(s)$ in the completion by $L_N(s)=\sum_{q=\ell^m\le N}q^{-s}/m$ over prime powers, keeping the other factors exactly. Denote the resulting differences by $d^{[N]}_{p-1,j}$, using one cutoff for the whole difference. Put $b=w-1/4=240$, $Y=w/b=961/960$ and $V=2/b+1/b^2$. For each fixed $j\ge0$ and $x\in[-\infty,\infty]$,
$$
 \frac{\log N(p)-p/b}{\sqrt{pV}}\longrightarrow x
 \quad\Longrightarrow\quad
 \frac{w d^{[N(p)]}_{p-1,j}}{Y^p}
       \longrightarrow (1-Y)^j[1-\Phi(x)],
$$
where $\Phi$ is the standard normal distribution function. Thus a subexponential cutoff eventually gives a negative first difference. Even a cutoff a fixed number of standard deviations above $p/240$ on the logarithmic scale eventually gives that wrong sign. When $x=+\infty$ the conclusion controls the larger scale $Y^p$ only.

To prove the limit, set $s(u)=1/2+\sqrt{w(1-u)}$ and define the positive weights
$$
 W_k(q)=\frac{k}{m}[u^k]q^{-s(u)},\qquad
 A_k(h)=\sum_{q=\ell^m} W_k(q)q^h=k[u^k]\log\zeta(s(u)-h).
$$
Indeed $q^{-s(u)}=q^{-16}\exp(\sqrt w\log q\,[1-\sqrt{1-u}])$ has positive nonconstant coefficients. The Euler expansion converges normally near $u=h=0$. The pole at $s(u)-h=1$ occurs at $u_h=(b-h-h^2)/w$. For some $r>u_0$ with $r<1$, uniformly for small complex $h$,
$$
 A_k(h)=u_h^{-k}+O(k r^{-k}).
$$
Here $(1-u/u_h)\zeta(s(u)-h)$ is holomorphic after removing the pole, and is nonvanishing on $|u|\le u_0$ at $h=0$. The disk maps into $\Re s\ge1$ with equality only at $s=1$, where the removed value is nonzero. Compactness gives nonvanishing on a slightly larger disk for $h$ near zero. A compatible holomorphic logarithm there and Cauchy's estimate give the error term.

Give $\log q$ probability mass $W_k(q)/A_k(0)$. Its moment generating function is
$$
 \frac{A_k(h)}{A_k(0)}
 =\left(\frac b{b-h-h^2}\right)^k(1+O(\eta^k)),\qquad \eta<1 ,
$$
uniformly on a smaller neighborhood of zero. The logarithm of the base has linear coefficient $1/b$ and quadratic coefficient $V/2$. Taking $h=it/\sqrt{kV}$ and centering by $k/b$ gives characteristic functions tending to $e^{-t^2/2}$. Thus the normalized prime-power weights converge in distribution to the standard normal.

For the normalized order-$k$ power sum the exact truncation error is $S_k^{[N]}-S_k=\sum_{q>N}W_k(q)$. At $k=p,\ldots,p+j$ the normalized cutoff has the same limit $x$, so the omitted probability tends to $1-\Phi(x)$ in each case, including the infinite endpoints by tightness. Now $A_k(0)\sim Y^k$ and the exact power sums are $o(Y^k)$ since $\max|y|<0.546$ and $\sum|y|<\infty$. Taking the fixed binomial difference gives the stated limit. The factor $Y$ is the mode arising from the uncancelled zero $s(s-1)=v-1/4$ in the truncated completion.

The slope-fifty-five proof includes the infinite tails in finitely many enclosures and transfers those enclosures to all degrees using the exact product for $F$. For $j$ proportional to $p$, the absolute binomial weights on the scale $Y^{p+\ell}$ sum to $Y^p(1+Y)^j$. This exceeds the magnitude of their signed sum by $((1+Y)/(Y-1))^j=1921^j$. The fixed-$j$ Gaussian limit gives no error estimate at that finer scale.

## A weaker conclusion at every slope

For every fixed real $c\ge0$, the differences $d_{p-1,\lfloor cp\rfloor}$ are positive for infinitely many $p$, with bounded gaps between such $p$. Any **finite** list of slopes has a common sequence with this property. This explains why even recurring positive observations on many rays cannot establish eventual positivity throughout all cones.

For each chosen $c$, put $z_y=y\exp(c\operatorname{Log}(1-y))$, using the principal logarithm. We have $|y|<0.546$ from the two isolations and the tail bound above, so $\Re(1-y)>0$. The maximum $D_c=\max_y|z_y|>0$ is attained at finitely many entries and every other modulus is bounded by $D_c'<D_c$. The summand is
$$
y^p(1-y)^{\lfloor cp\rfloor}=z_y^p(1-y)^{-\{cp\}} .
$$
For all maximizing entries at all the chosen slopes, there are arbitrarily large $p$ with the phases $(z_y/|z_y|)^p$ simultaneously close to $1$. These returns have bounded gaps because every forward orbit of the generating rotation is dense in the compact closure of its powers. Finitely many backwards translates of the return neighborhood therefore cover that closure. Since $0\le\{cp\}\le1$ and $|\arg(1-y)|<\pi/2$, the normalized maximizing terms then have real parts bounded below by a positive constant. The other terms sum to $O((D_c')^{p-1})$, using $\sum_y|z_y|<\infty$ and boundedness of $(1-y)^{-\{cp\}}$. The maximizing terms give strict positivity on all sufficiently large returns.

## A criterion at an arbitrary fixed slope

For $c>0$ let $M_c$ consist of the transformed modes maximizing $H_c(y)=|y|\,|1-y|^c$. This set is finite because the modes accumulate only at zero. The following local criterion includes ties at the maximum.

* If every member of $M_c$ is real, there is an open interval $I$ about $c$ and a $p_0$ such that $d_{p-1,j}>0$ for every $p\ge p_0$ and every $j/p\in I$.
* If $M_c$ contains even one nonreal member, there are infinitely many negative differences with $j/p\to c$. Their indices can be chosen as $p=k+r$, $j=\lfloor ck\rfloor+m-r$ for fixed nonnegative integers $m,r$.

For the first assertion fix one maximizing real mode $a$. At $c$ the supremum over all nonreal modes is strictly below $H_c(a)$, if any nonreal modes exist. The strict gap persists on a small closed interval about $c$. Indeed, $H_{c'}(y)\to0$ uniformly there as $y\to0$, and only finitely many other modes remain. Thus $H_{c'}(y)\le q H_{c'}(a)$ for all nonreal modes with a common $q<1$. The sums $\sum_y H_{c'}(y)$ are uniformly bounded by absolute summability of $|y|$. At $c'=j/p$ the entire nonreal contribution has modulus at most $(qH_{c'}(a))^{p-1}\sum_y H_{c'}(y)$. For all sufficiently large $p$, the single real mode exceeds this bound uniformly.

For the second assertion put $D=\max H_c$ and $z_y=y\exp(c\operatorname{Log}(1-y))$. Choose an unbounded sequence of $k$ for which $(z_y/D)^k\to1$ simultaneously for all $y\in M_c$. We need a real polynomial $P$ which equals $-1$ on the nonreal maximizers and is positive but arbitrarily small on $[0,1]$. Let $Q(x)=\prod_\alpha(x-\alpha)(x-\bar\alpha)$ over one member of each distinct nonreal maximizing pair, and $L=\max_{[0,1]}Q$. For any $\epsilon>0$ take
$$
 P(x)=\epsilon-(1+\epsilon)(1-Q(x)/L)^h .
$$
Since $\min_{[0,1]}Q>0$, a sufficiently large $h$ gives $0<P\le\epsilon$ on $[0,1]$.

Along the chosen sequence, divide $\sum_y y^k(1-y)^{\lfloor ck\rfloor}P(y)$ by $D^k$. At every maximizing mode the additional factor $(1-y)^{-\{ck\}}$ has real part bounded below by a positive constant and modulus bounded above, uniformly in $k$, because $\Re(1-y)>0$. The nonreal maximizing modes therefore give a strictly negative real contribution bounded away from zero for large $k$. The real maximizing modes contribute $O(\epsilon)$, with a constant independent of $\epsilon$. Choose $\epsilon$ sufficiently small. All remaining terms tend to zero in the normalized sum, by the strict gap below $D$ and $\sum_y|z_y|<\infty$.

For sufficiently large fixed degree $m$, all Bernstein coefficients of $P$ are positive. Indeed the coefficients of $x^\ell$ are $(r)_\ell/(m)_\ell$ with falling factorials, uniformly close to $(r/m)^\ell$ for $0\le r\le m$. Strict positivity on $[0,1]$ now suffices. The unnormalized sum is therefore a positive linear combination of $w d_{k+r-1,\lfloor ck\rfloor+m-r}$, $0\le r\le m$. At least one fixed $r$ gives negative differences infinitely often.

For an off-line zero $\rho$, set $c_\rho=|1-y|/|y|=|\rho-1/2|^2/w$. The maximum of $x(1-x)^c$ on $[0,1]$ is $c^c/(1+c)^{1+c}$. At $c=c_\rho$, the ratio of $H_c(y)$ to this real maximum is $(|y|+|1-y|)^{1+c}>1$. Therefore every maximizing mode is nonreal throughout some neighborhood of $c_\rho$. Any rational $c=a/b$ in that neighborhood gives negative differences on a ray with fixed integer offsets by taking $k$ divisible by $b$ in the simultaneous return argument. In particular, eventual positivity in $j\le Cp$ excludes an off-line zero with $|\rho-1/2|^2\le wC$, including the boundary by choosing $a/b<C$.

For every fixed $C$, a strict real maximum over the nonreal modes at each slope in $[0,C]$ would, by compactness, give one degree threshold for the whole cone. The remaining finitely many signs could then be tested from the Euler moments. The interpolation calculation supplies this domination through fifty-five. The [large-slope theorem](prime_positivity_region.md#positivity-on-intervals-at-arbitrarily-large-slopes) controls every degree on an unbounded open set of positive lower density. It selects intervals using the combined negative part of the off-line contributions.

Even complete coverage of a half-line of slopes would leave a finite gap to address. To see the limitation of propagation, fix $C_0$ arbitrarily and form a comparison moment sequence with real modes $a_k>0$ decreasing to zero, $a_1<1$, $\sum a_k<\infty$. Add one reflected pair $y,\bar y$ with $y=w/(w+(t-i\delta)^2)$, $0<\delta<1/2$ fixed and $t$ so large that $2|y|<a_1(1-a_1)^{C_0}$. For every $0\le c=j/p\le C_0$ the first real mode exceeds the pair in modulus at every degree. For sufficiently large $c$ the same holds using a small $a_k$ with $1-a_k>|1-y|$, because $2(|y|/a_k)(|1-y|/(1-a_k))^c<1$.

Near $c=|1-y|/|y|$ the pair exceeds the maximum over all real modes, by the formula above. Choose integers $p_0,j_0$ with $j_0/p_0$ in this neighborhood and $y^{p_0}(1-y)^{j_0}$ of nonzero argument modulo $2\pi$. Such a choice exists by trying two consecutive $j_0$ for sufficiently large $p_0$, since $1-y$ is nonreal. Along infinitely many multiples of this ray the pair has cosine at most $-1/2$, while the real contributions are exponentially smaller by $\sum a_k<\infty$. This model satisfies the same moment recurrence and has negative entries between two regions of all-degree positivity. The ordinary Euler product supplies additional information that a proof across the gap must exploit.

## Bounded gaps in each row of every fixed cone

Fix any finite $C>0$, put $D_c=\max_y |y|\,|1-y|^c$, and let $p=n+1$. There are constants $L=L(C)\in\mathbb N$, $\eta>0$ and $p_0$ such that for **every** $p\ge p_0$ and $0\le j\le Cp$,
$$
 \max_{0\le \ell\le L} w\,d_{p-1,j+\ell}\ \ge\ \eta D_{j/p}^{\,p}.
$$
Thus every block of $L+1$ consecutive entries contained in a sufficiently high row of the cone has a positive entry. The width is independent of the degree. For $C>55$ this conclusion allows negative entries between positive ones.

To prove this, write $u_y=1-y$. The [Euler enclosures](#the-angular-bound-and-the-first-two-modes) and the critical strip give $0<|y|<0.546$, $|u_y|<1$ and $\sum_y|y|<\infty$. Indeed $2\Re y>|y|^2$ follows from the argument bound. One known real mode $a$ gives $D_c\ge d_*=a(1-a)^C>0$. Retain the finite set $S$ of distinct modes with $|y|\ge d_*/2$. Uniformly in $c=j/p\in[0,C]$ and every integer $\ell\ge0$,
$$
 \frac{w d_{p-1,j+\ell}}{D_c^p}
 =\sum_{y\in S} v_y u_y^\ell+O(2^{1-p}),\qquad
 v_y=\frac{m_y y^p u_y^j}{D_c^p}.
$$
The tail bound follows by factoring out $(d_*/2)^{p-1}\sum_{y\notin S}|y|$, with multiplicities in the sum. The coefficients lie in a compact set defined by $|v_y|\le m_y$, conjugate symmetry, $v_y\ge0$ for real modes, and $\max|v_y|\ge1$. The last inequality holds because $S$ contains every maximizer.

There is a polynomial $P(X)=\sum_{\ell=0}^L b_\ell X^\ell$ with **all** $b_\ell>0$ and $L\ge |S|-1$ vanishing at each nonreal $u_y$ in $S$. For each distinct conjugate pair choose $k$ with $\Re(u_y^k)\le0$. The factor $X^{2k}-2\Re(u_y^k)X^k+|u_y|^{2k}$ has nonnegative coefficients and vanishes at both points. The product $Q$ of these factors has positive constant and leading coefficients. Multiplication by $1+X+\cdots+X^{\deg Q+|S|}$ fills every coefficient.

For any admissible coefficient vector let $s_\ell=\sum_{y\in S}v_yu_y^\ell$, which is real. Then $\sum b_\ell s_\ell=\sum_{y\in S\cap\mathbb R}v_yP(u_y)\ge0$. If all $s_\ell\le0$, the strict positivity of the $b_\ell$ forces them all to vanish. The first $|S|$ equations form an invertible Vandermonde system, contradicting $\max|v_y|\ge1$. Compactness gives a uniform positive lower bound for $\max s_\ell$. Absorbing the tail proves the assertion. The argument gives existence of $L(C)$, without a numerical upper bound based solely on the displayed value of $C$.

There is a converse sign count. If $\rho$ is off the critical line, choose a closed slope interval of positive length around $c_\rho$ on which the real maximum on $[0,1]$ stays strictly below $D_c$, as in the preceding criterion. After normalization the real coefficients on this interval are uniformly $O(q^p)$ for a $q<1$. Discard them and apply the same finite-dimensional argument to the **negatives** of the remaining coefficients. Each sufficiently long block of consecutive $j$ in that interval contains a negative difference in every sufficiently high row. Disjoint blocks give at least $\kappa p$ negative differences per row for some $\kappa>0$.

Consequently it would suffice to prove directly from the primes that for every finite $C$,
$$
 \liminf_{p\to\infty}\frac1p\#\{0\le j\le Cp : d_{p-1,j}<0\}=0.
$$
Indeed an off-line zero would contradict this for a cone containing its interval. Conversely RH makes the count zero. The [Gaussian mean square of ordinary prime powers](gaussian_prime_pairs.md) gives a separate arithmetic test for this same obstruction. Vanishing density and pointwise positivity at arbitrary slopes remain open in the untwisted argument.
