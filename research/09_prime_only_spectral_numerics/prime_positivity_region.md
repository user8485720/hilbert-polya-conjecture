# A prime-side positivity region for the zeta moment differences

At $w=961/4$, the [untwisted Euler-moment proof](untwisted_cone.md) gives $d_{n,j}>0$ for $j\le55(n+1)$ at every degree. The estimates below give complementary results for large $j$, and quantify what a verified zero height adds.

Fix the Euler point $w>1/2$. Use $b_n=w^n p_{n+1}(w)$ and the differences
$d_{n,j}=\sum_{\ell=0}^j(-1)^\ell\binom j\ell b_{n+\ell}$ from the [prime-moment construction](prime_moment_operator.md). All logarithms are natural.

**Theorem.** Put $p=n+1$. For every fixed $K>1/(2w)$, as $p\to\infty$, uniformly over all integers $j\ge Kp^2/\log\log p$,
$$
d_{p-1,j}=(1+o(1))\,
\frac{A_{p,j}}{2\pi w}\log\frac{T}{2\pi},
\qquad
T=\sqrt{wj/p},\qquad
A_{p,j}=\frac{\sqrt w}{2}\,\mathrm B(j+1/2,p-1/2).
$$
In particular every difference in this range is strictly positive once $p$ is sufficiently large in terms of $w,K$. At $w=961/4$, any $K>2/961$ works. For each fixed $p\ge1$ one also has
$$
d_{p-1,j}\sim\frac{\Gamma(p-1/2)}{8\pi\sqrt w}
                  j^{1/2-p}\log j\qquad(j\to\infty).
$$
The estimates establish existence of the cutoffs and give no numerical value for the first admissible degree. Both conclusions use the unconditional explicit formula. Positivity at unrestricted pairs of indices would give RH by the fixed-point moment criterion.

## The explicit formula and its normalization

For a nontrivial zeta zero $\rho$, put $z_\rho=(\rho-1/2)/i$ and define the even rational function
$$
h(z)=\frac{w^p z^{2j}}{(w+z^2)^{p+j}}.
$$
The genus-zero product for $F(w)=\xi(1/2+\sqrt w)$ gives $d_{p-1,j}=w^{-1}\sum_{\Im\rho>0}h(z_\rho)$, with multiplicities. Indeed $h(z_\rho)=y_\rho^p(1-y_\rho)^j$ with $y_\rho=w/(w+z_\rho^2)$. Each pair $\rho,1-\rho$ gives the same summand and exactly one member has positive imaginary part. There are no real zeros in $(0,1)$ by the alternating eta series. Thus the all-zero sum is $2w d_{p-1,j}$. Absolute convergence follows from $h(z)=O_{w,p,j}(|z|^{-2p})$ and the Riemann–von Mangoldt count.

Write $\widehat h(v)=\int_{\mathbb R}h(t)e^{-2\pi itv}\,dt$ and $\Omega(t)=\Re\psi(1/4+it/2)-\log\pi$, where $\psi=\Gamma'/\Gamma$. Fix $1/2<d<\sqrt{w/2}$. The poles $\pm i\sqrt w$ lie outside the closed strip $|\Im z|\le d$, and the stated polynomial decay holds uniformly there for each $p,j$. The Guinand–Weil formula, divided by $2w$ and using evenness in both integrals and Fourier arguments, gives
$$
w d_{p-1,j}=h(i/2)+\frac1{2\pi}\int_0^\infty h(t)\Omega(t)\,dt
 -\frac1{2\pi}\sum_{m\ge2}\frac{\Lambda(m)}{\sqrt m}
     \widehat h\!\left(\frac{\log m}{2\pi}\right).
\tag{1}
$$
In particular both polar evaluations and both signs of the gamma integral occur in the all-zero identity. [Carneiro, Milinovich and Soundararajan, *Fourier optimization and prime gaps*, Lemma 6](https://home.olemiss.edu/~mbmilino/PrimeGaps.pdf)

## The real integral

Substitution $v=t^2/w$ gives $\int_0^\infty h(t)\,dt=A_{p,j}$. Inserting $t^s$ and differentiating at $s=0$ gives
$$
\frac{1}{A_{p,j}}\int_0^\infty h(t)\log\frac{t}{2\pi}\,dt
=\log\frac{\sqrt w}{2\pi}
  +\frac{\psi(j+1/2)-\psi(p-1/2)}2 .
\tag{2}
$$
For $t>0$, $|\Omega(t)-\log(t/(2\pi))|\ll 1/t$. This follows from Stirling's estimate at large $t$ and boundedness of $\Omega$ at the origin. The integral of $h(t)/t$ divided by $A_{p,j}$ is
$w^{-1/2}\mathrm B(j,p)/\mathrm B(j+1/2,p-1/2)\ll 1/T$ for $j,p\ge1$, by the gamma ratio estimates. Thus replacing the logarithm in (2) by $\Omega$ costs $O(1/T)$. In the uniform range the result is $\log(T/(2\pi))+O(1/p+1/j+1/T)$, including the contribution from the origin. [Stirling expansions for the gamma and digamma functions](https://dlmf.nist.gov/5.11)

## The cost of evaluating the Fourier transform off the real axis

Write $a=p/j$, $H=T/\sqrt p$ and $M=h(T)$. The real kernel has its maximum on the positive axis at $T$. Stirling's formula in the exact beta integral gives, uniformly as $p\to\infty$ and $j/p\to\infty$,
$$
A_{p,j}=MH\sqrt{\pi(1+a)/2}\,[1+O(1/p+1/j)].
\tag{3}
$$
For fixed $d$ as above and every $\epsilon>0$, in the same limit,
$$
\int_{\mathbb R}|h(t-id)|\,dt
\ll_{w,d,\epsilon} A_{p,j}\exp\!\left(\frac{2d^2+\epsilon}{H^2}\right).
\tag{4}
$$

To prove (4), set $u=t^2+d^2$ and $r=\sqrt u/T$. The exact identity
$$
|h(t-id)|=h(\sqrt u)
\left(1-\frac{4wd^2}{(w+u)^2}\right)^{-(p+j)/2}
\tag{5}
$$
follows by taking moduli. For any fixed $0<\eta<1/2$ and $r\ge1-\eta$, the logarithm of the correction factor is at most
$$
(1+o(1))\frac{2d^2}{H^2}\frac{1+a}{(r^2+a)^2}.
$$
The error is uniform there since $T\to\infty$. Choose $\eta$ small enough in terms of $d,\epsilon$ to bound this by $(2d^2+\epsilon)/H^2$. On either half-axis the change from $|t|$ to $\sqrt u$ has bounded inverse Jacobian in this range. Integration of $h(\sqrt u)$ therefore costs $O(A_{p,j})$.

On $1/2\le r\le1-\eta$, (5) costs at most $\exp(O_d(H^{-2}))$ and $h(rT)\le M e^{-c_\eta p}$. The latter follows by integrating
$$
\frac{d}{dr}\log h(rT)=-\frac{2p(r^2-1)}{r(r^2+a)}
$$
from $r$ to $1$. Since $H^{-2}=pa/w=o(p)$, this interval contributes $O(MT e^{-c'_\eta p})=o(A_{p,j})$.

For $r\le1/2$ and $|t|\ge D$, choose $D$ depending only on $w,d$ so that $|w+(t-id)^2|\ge u+3w/4$. Indeed subtracting the squared modulus from $(w+u)^2$ gives $4wd^2$. Then
$$
|h(t-id)|\le \frac{w^p u^j}{(u+3w/4)^{p+j}},
$$
which increases up to $u=3T^2/4$. At the endpoint $u=T^2/4$ its ratio to $M$ is
$$
\left[4\left(\frac{1+a}{1+3a}\right)^{1+1/a}\right]^p .
$$
The bracket tends to $4e^{-2}<1$, giving another $o(A_{p,j})$ after integration over length $O(T)$. Finally on $|t|\le D$ the ratio $|(t-id)^2/(w+(t-id)^2)|$ is bounded by a constant $q<1$, because the difference of the squared denominator and numerator is $w(w+2t^2-2d^2)>0$. The compact piece costs $O(C^p q^j)$ with fixed $C,q$. The compact contribution is $o(A_{p,j})$ because the identity $M=(a/(1+a))^p(1+a)^{-j}$ gives $\log(1/M)\le p\log(1+j/p)+p=o(j)$ and $|\log H|=o(j)$. This proves (4). The pole term in (1) has modulus $(w/(w-1/4))^p(4w-1)^{-j}$ and is likewise $o(A_{p,j})$, using $w>1/2$.

For $m\ge2$, shift the integration line in $\widehat h((\log m)/(2\pi))$ to $\Im z=-d$. The sign supplies $m^{-d}$ and the end integrals vanish by strip decay. Since $\sum_{m\ge2}\Lambda(m)m^{-1/2-d}<\infty$, the absolute value of the prime term in (1) is $O_{w,d,\epsilon}(A_{p,j}\exp((2d^2+\epsilon)/H^2))$.

Given $K>1/(2w)$, take $d>1/2$ sufficiently close to $1/2$ and $\epsilon>0$ sufficiently small that $d<\sqrt{w/2}$ and $\theta=(2d^2+\epsilon)/(wK)<1$. Throughout the range of the theorem,
$$
H^{-2}=\frac{p^2}{wj}\le\frac{\log\log p}{wK},
\qquad
\log T\ge (1/2+o(1))\log p .
$$
Hence the exponential in the prime error is at most $(\log p)^\theta=o(\log T)$ uniformly. Substitution into (1) proves the first assertion.

## Fixed degree

For fixed $p$ and $j\to\infty$, the same contour gives a smaller error by integration by parts. On $|t|\ge D$ with $D$ sufficiently large, $z=t-id$ satisfies
$$
|h(z)|\ll_{w,d,p}|t|^{-2p}e^{-c_w j/t^2},\qquad
\frac{h'(z)}{h(z)}=\frac{2(jw-pz^2)}{z(w+z^2)}.
$$
The exponential bound follows from $|w+z^2|^2-|z^2|^2=w(w+2t^2-2d^2)$. On $|t|\le D$, $|h'(t-id)|\ll_{w,d,p}(1+j)q^j$ by the compact estimate above. On the two tails integration of $(j/|t|^3+1/|t|)|t|^{-2p}e^{-c_w j/t^2}$ gives $O_{w,d,p}(j^{-p})$ by substitution $v=j/t^2$. Integration by parts on the shifted line therefore gives
$$
\left|\widehat h\!\left(\frac{\log m}{2\pi}\right)\right|
\ll_{w,d,p}\frac{m^{-d}}{\log m}\,j^{-p}.
$$
The pole evaluation decays exponentially. Equation (2) approximates the gamma integral with error $O(A_{p,j}/T)=O_{w,p}(j^{-p})$. Consequently
$$
d_{p-1,j}=\frac{A_{p,j}}{2\pi w}\left[
\log\frac{\sqrt w}{2\pi}+\frac{\psi(j+1/2)-\psi(p-1/2)}2
\right]+O_{w,p}(j^{-p}).
$$
The fixed-degree assertion follows from $A_{p,j}\sim (\sqrt w/2)\Gamma(p-1/2)j^{1/2-p}$ and $\psi(j+1/2)\sim\log j$, including $p=1$.


## Positivity on intervals at arbitrarily large slopes

**Theorem.** At $w=961/4$ there is an open set $\mathcal C\subset(1,\infty)$ such that
$$
 \liminf_{Y\to\infty}\frac{|\mathcal C\cap[1,Y]|}{Y}>0,
 \qquad d_{p-1,j}>0\quad\text{for every }p\ge1,\ j\ge0
       \text{ with }j/p\in\mathcal C .
$$
Here $p,j$ are integers and $|\cdot|$ denotes length. The same intervals work at every degree, including $p$ of order $S^2\log^2 S$ for $S=\sqrt{wj/p}$. The theorem concerns the individual slopes in $\mathcal C$. Positivity on the entire cone $0\le j\le Cp$ for arbitrary $C$ remains open in the untwisted construction.

The contribution of a conjugate pair can become negative only after its phase has rotated by at least $\pi/2$. We bound the largest possible negative contribution over every degree, then select intervals on which one simple critical-line zero exceeds the combined loss. The arithmetic inputs are two unconditional estimates for ordinary zeta. The first counts separated simple zeros. The second bounds the total horizontal displacement beyond a shifted line by a mean square involving a finite Möbius sum.

### Counting separated ordinates

Let $N=N(X)$ count the zeros with $0<\gamma\le X$, with multiplicity. Write $\ell=2\pi/\log X$, $\tau=0.225$, $h=\tau\ell$. Let $Q$ count the zeros to the right of the line, with multiplicity, and put $f=Q/N$. Let $2R$ be the total multiplicity of the repeated critical-line zeros. The candidate centers are the $d$ simple critical-line ordinates farther than $2h$ from every other simple critical-line ordinate through $X$.

Put $m=2.581$ and $E=1.328$. Then
$$
 \frac{d-R-Q}{N}\ \ge\
 A+Bf-o(1),\qquad
 A=\frac{4-m-E}{3-m},\qquad B=\frac{3m-7}{3-m}.
$$
To see this, group the other simple zeros into $a_2$ pairs and $a_3$ triples as in Lamzouri's (2.8)–(2.28), so $N=d+2a_2+3a_3+2R+2Q$. In (2.28) the distinct repeated ordinates and distinct reflected pairs number at most $R$ and $Q$, respectively. The two penalties per grouped zero are $2(2-\kappa_0)$ and $\tfrac43(3-\tfrac43\kappa_0-\tfrac23\kappa_1)$. Here $\kappa_0,\kappa_1$ are the minima of the smoothed kernel on $[-2\tau,2\tau]$ and $[-4\tau,4\tau]$. The limiting kernel is decreasing on $[0,1]$ by (3.1)–(3.4), since each cosine in its integral decreases there. Its values at $0.45,0.90$ exceed $0.7188,0.1599$, respectively. Both penalties are strictly below $m$ for sufficiently small fixed smoothing. Lemma 3.1 bounds the pair sum by $(E+o(1))N$. Equation (2.28), before the simplification following (2.29), bounds it below by
$$
 4N-3d-4(R+Q)-m(N-d-2R-2Q).
$$
Rearrange and use $3m-7>0$ and $R+Q\ge Q$ to obtain the stated bound. [Lamzouri, §§2.1 and 3.1](https://arxiv.org/html/2610.26841v2)

For each right-side zero write $\delta=\beta-1/2>0$ and $u=\delta/\ell$. We also need the estimate
$$
 \frac1N\sum_{0<\gamma\le X,\,\delta>0}u
 \ \le\ 0.21 f+0.0242+o(1).
$$
Take $a=2\pi(0.21)$, $\sigma=1/2+a/\log X$, $\theta=0.49$. On a dyadic interval $[T,2T]$ apply Young's estimate at height $2T$. Put $M=(2T)^\theta$, $P(v)=v$, and
$$
 D(s)=\sum_{n\le M}\mu(n)n^{\sigma-1/2-s}
        P\!\left(\frac{\log(M/n)}{\log M}\right).
$$
With $a_T=a\log(2T)/\log X$, Lemma 3 at equal real shifts $a_T/\log(2T)$ bounds the mean square of $\zeta D$ on $\Re s=\sigma$ over this interval by $I(a_T)+o(1)$, where
$$
 I(t)=1+\frac{1-e^{-2t}}{2t\theta}
      \left(1-t\theta+\frac{(t\theta)^2}{3}\right).
$$
Indeed the two derivatives in his (3.3) give $\int_0^1(P'-t\theta P)^2$. A smooth majorant of the interval with transition widths $O(T/\log T)$ gives the same upper bound for its unweighted mean. [Young, *A short proof of Levinson's theorem*, §3](https://arxiv.org/pdf/1002.4403)

Littlewood's lemma for $\zeta D$ and Jensen's inequality now give
$$
 \sum_{T<\gamma\le2T}(\beta-\sigma)_+
 \le \frac{T}{4\pi}\log I(a_T)+o(T).
$$
Zeros of $D$ in the rectangle add nonnegative terms. For the boundary estimates choose a fixed large right edge $b_0$ where the absolute sum of the nonconstant Dirichlet coefficients of $\zeta D$, weighted by $n^{-b_0}$, is below $1/2$ uniformly in $T$. The series for $\log(\zeta D)$ there has zero constant term and a bounded absolute sum, so the integrated right edge is $O(1)$. On either horizontal edge the variation of argument is $O(\log T)$. Indeed Jensen's formula on two fixed concentric disks about $b_0$ bounds the number of zeros of the analytic continuation of $x\mapsto\Re[(\zeta D)(x+it)]$ along the segment. Its value at $b_0$ exceeds $1/2$ and its modulus on the larger disk grows at most polynomially in $T$. Endpoints can be moved by less than one to avoid boundary zeros, at a cost $O(\log T)$ in the zeta sum.

Sum over the top $k$ dyadic intervals through $X$ with $k$ fixed. On each, $a_T\to a$. The remaining sum below $2^{-k}X$ is $O(2^{-k}X)$ by the unshifted first-displacement estimate in Lamzouri's Lemma 3.2. Sending $k$ to infinity gives $\sum(\beta-\sigma)_+\le X\log I(a)/(4\pi)+o(X)$. Now $N\ell\sim X$, $\delta\le0.21\ell+(\beta-\sigma)_+$, and $\log I(a)/(4\pi)<0.0242$. This proves the horizontal estimate. [Lamzouri, Lemma 3.2](https://arxiv.org/html/2610.26841v2)

### Selecting intervals by the negative contribution

For $v\le1$ put $F(v)=1$. For $v>1$ define
$$
 B_v=\tfrac12(v-1/v),\qquad
 F(v)=\min\!\left(1,\frac{2\exp[-B_v(\pi-\arctan B_v)]}{\sqrt{1+B_v^2}}\right).
$$
The second entry is $\sup_{t\ge0}2e^{-B_vt}(-\cos t)_+$. The maximum occurs in the first negative lobe at $t=\pi-\arctan B_v$. Thus $F$ is nonincreasing and $\int_0^\infty F(v)\,dv<1.84$. The latter bound follows from a rational upper sum on $[0,12]$ of mesh $0.01$, which is below $1.838468$. For $v\ge12$, $B_v\ge0.49v$ bounds the remaining integral by $0.00026$. The accompanying rational calculation supplies the upper ordinates of the mesh, the kernel bounds, the shifted-moment bound and the count below. [Certificate for the constants](certify_slope_budget.py)

Set $e=\eta=0.001$, $b=0.0004$ and $s_0=bh/4$. For a candidate center define
$$
 D_0(t_0)=\sum_{0<\gamma\le X,\,\delta>0}
 F\!\left(\frac{|\gamma-t_0|-4s_0}{(1+e)\delta}\right),
$$
with multiplicities. At each level $0<t<1$ the centers where one summand exceeds $t$ lie in an interval of radius $4s_0+(1+e)\delta|\{v\ge0:F(v)>t\}|$. Their spacing $>2h$ bounds their number by one plus this radius divided by $h$. Integrating in $t$, the cost of one right-side zero summed over all centers is at most $1+b+(1+e)1.84u/\tau$.

Remove centers within $bh$ of a repeated critical-line ordinate, costing at most $R$ centers. Remove also those with $D_0(t_0)\ge1-\eta$. By summing the last bound and dividing by $1-\eta$, the fraction remaining is at least
$$
 A+Bf+f-
 \frac{(1+b)f+[(1+e)1.84/\tau](0.21f+0.0242)}{1-\eta}
 -o(1)>0.0188+0.0510 f-o(1).
$$
Retain $X/500<t_0<X-2X^{1/4}$. The Riemann–von Mangoldt count removes at most $(0.002+o(1))N$ further centers. There are more than $0.016N$ survivors for sufficiently large $X$. Their closed intervals $I_0=[t_0-s_0,t_0+s_0]$ are disjoint, and each contains precisely one zero ordinate. For every off-line pair
$$
 d_0=|\gamma-t_0|>(1+e)\delta+bh . \tag{6}
$$
Indeed a summand with argument at most one would by itself cost one. For ordinates beyond $X$ the endpoint cutoff gives (6).

On each fixed $I_0$ the ordinary prime cosine sum
$A_Y(v)=\sum_{n\le e^{3Y}}\Lambda(n)n^{-1/2}e^{-(\log n)^2/(4Y)}\cos(v\log n)$
therefore has the local mean square
$$
 \lim_{Y\to\infty}Y^{-1/2}\int_{I_0}|A_Y(v)|^2\,dv=\pi\sqrt{\pi/2}.
$$
Equation (6) puts each off-line ordinate farther than $\delta$ from the interval with a fixed positive margin. The single interior real zero gives the limit in the Gaussian explicit formula. The gamma term is bounded there, the pole term decays exponentially, and the unit-interval zero count controls the Gaussian tails. [Gaussian explicit formula and normalization](gaussian_prime_pairs.md#proof-of-the-growth-formula)

### Magnitude and sign of a single contribution

For $S\in I_0$ set $c=S^2/w$, $y(z)=w/(w+z^2)$ and $H_S(z)=|y(z)|\,|1-y(z)|^c$. The center contributes $H_S(t_0)^p>0$ to $w d_{p-1,j}$ when $j=cp$. Consider an off-line pair $z=\gamma\pm i\delta$ with $x=|\gamma-S|\le S^{1/4}$. Its ordinate is below $X$ by the upper cutoff. Write $s=|S-t_0|$ and $v=(d_0-4s_0)/[(1+e)\delta]$. We have $v>1$, $x\ge3s$ and $x-s\ge(1+e)v\delta$ by (6).

Use the analytic logarithm $G(z)=\log y(z)+c\log(1-y(z))$ with real values on the positive real axis near $S$. Put $A_z=G(t_0)-\Re G(\gamma-i\delta)$, $\phi=|\Im G(\gamma-i\delta)|$ and $L=2/(w+S^2)$. The exact derivative is $G'(z)=2(S^2-z^2)/(z(w+z^2))$. Thus $G'(S)=0$, $G''(S)=-2L$ and $|G'''(z)|\ll S^{-3}$ on the neighborhood in question. Taylor's theorem gives, for some $\epsilon=O(S^{-3/4})$ uniform in the center and pair,
$$
 A_z\ge L[(1-\epsilon)x^2-(1+\epsilon)(s^2+\delta^2)],\qquad
 \phi\le 2L(1+\epsilon)x\delta .
$$
For the phase, integrate $G'$ vertically from $\gamma$ and use $\delta\le x$. This bounds the remainder by $O(\delta(x+\delta)^2/S^3)$ even for arbitrarily small $\delta$. The two estimates imply $A_z\ge B_v\phi$. In detail, after division of the first lower bound by $L(1+\epsilon)x$, its right side is at least
$$
 (1-O(\epsilon))(x-s)-\frac{\delta^2}{x-s}
 \ \ge\ v\delta-\frac{\delta}{v}
$$
for large $X$. The first inequality uses $s^2/x\le s$ and $x\ge3s$, and the second uses the fixed factor $1+e$ in the bound for $x-s$. The normalized negative part of the pair is $2e^{-pA_z}(-\cos(p\phi))_+$. For $\phi>0$ this is bounded by the *unclipped* supremum defining $F(v)$. For $\phi=0$ it vanishes. Every summand on a retained center is below $1-\eta$, so clipping is inactive. The total normalized negative part of all these pairs is consequently less than $1-\eta$, simultaneously for every $p$ and $S\in I_0$.

### Completing the degree range

For $p\ge S^2$ the remaining off-line pairs are negligible. To check this put $u=(\gamma^2+\delta^2)^{1/2}$. Identity (5) gives
$$
 \log H_S(\gamma-i\delta)=G(u)-\frac{1+c}{2}
     \log\!\left(1-\frac{4w\delta^2}{(w+u^2)^2}\right),
$$
using the real logarithm at $u$. For $S/2\le\gamma\le2S$ integration of $G'$ gives $G(S)-G(u)\gg (u-S)^2/S^2$, the logarithmic correction is $O(S^{-2})$, and $G(S)-G(t_0)=O(s_0^2/S^2)$. When $|\gamma-S|>S^{1/4}$ this bounds $H_S(z)/H_S(t_0)$ by $\exp(-c_1 S^{-3/2})$ for some fixed $c_1>0$.

For $\gamma>2S$ the real loss is bounded below by a positive constant and the correction is $O(S^{-2})$. For $\gamma<S/2$ and $u$ above a large fixed constant, integrating $G'$ from $u$ to $3u/2$ gives a loss $\gg S^2/u^2$ while the correction is $O_w(S^2/u^4)$. On the remaining compact set $|1-y(z)|$ is bounded strictly below one since $w>1/2$. These estimates give $H_S(z)/H_S(t_0)\le q_0<1$ outside the comparable range, uniformly for large $S$. Finally $H_S(t_0)\asymp_w S^{-2}$, $\sum_\rho |y(z_\rho)|<\infty$ and $|1-y|<1$. Retain one factor $H_S(z)/H_S(t_0)$ for summation and use the exponential bound on the other $p-1$ factors. The total normalized tail is $O(S^2e^{-c_2\sqrt S})<\eta$ for sufficiently large $X$. All other critical-line terms are positive. The center therefore exceeds the entire negative contribution.

For $p\le S^2$ the prime estimate at the start of this note gives positivity directly. Indeed $j=pS^2/w\ge p^2/w$ lies in the uniform range for all sufficiently large $p$, and the fixed-degree estimate treats the finitely many smaller $p$ as $X$ grows. This proves the sign at every degree.

Map the interiors of the retained intervals by $S\mapsto S^2/w$ and take their union over all sufficiently large integer $X$. At each such $X$ the intervals have total ordinate length $\gg N h\gg X$ and $S\gg X$ throughout. Their image has length $\gg X^2/w$ below $X^2/w$. Taking $X=\lfloor\sqrt{wY}\rfloor$ proves the asserted positive lower density.

## What a verified finite height gives at all degrees

**Theorem.** Fix $w=961/4$. Suppose every nontrivial zeta zero with $0<\Im\rho\le U$ lies on the critical line, where $U\ge3\cdot10^{12}$. Then $d_{p-1,j}>0$ throughout both regions
$$
1\le p\le U,\qquad 0\le j\le U^3/w,
\qquad\qquad
p\ge1,\qquad 0\le j\le p(U-8)^2/w.
$$
In particular the published verification at $U=3\cdot10^{12}$ gives an unconditional all-degree slope $(U-8)^2/w>3.74\cdot10^{22}$. The loss of eight is measured in zero ordinate. [Platt and Trudgian, *The Riemann hypothesis is true up to* $3\cdot10^{12}$](https://arxiv.org/abs/2004.09765)

**The rectangle and the lower slopes.** Write $z=t-i\delta$, where $t=\Im\rho>0$ and $\delta=\Re\rho-1/2$. Each summand in $w d_{p-1,j}$ is $h(z)=y^p(1-y)^j$, with $y=w/(w+z^2)$. The verified zeros contribute positive real numbers. For $t>U$, the arguments of $y$ and $1-y$ have opposite signs when $\delta\ne0$, and their absolute tangents give
$$
|\arg y|\le\frac{2t|\delta|}{w+t^2-\delta^2}\le\frac1t,\qquad
|\arg(1-y)|\le\frac{2wt|\delta|}{(t^2+\delta^2)^2+w(t^2-\delta^2)}\le\frac{w}{t^3}.
$$
Throughout the rectangle, $|p\arg y+j\arg(1-y)|\le\max(p/t,jw/t^3)<1$. Every summand therefore has positive real part. Reflection across the critical line makes the full sum real.

For the cone put $B=U^2/w$ and $S=\sqrt{wj/p}$. The rectangle covers $p\le U$ whenever $S\le U$. Suppose henceforth that $p>U$. We use the explicit bound
$$
\left|N(v)-\frac{v}{2\pi}\log\frac{v}{2\pi e}\right|
\le E(v)=0.10076\log v+0.24460\log\log v+8.08344\qquad(v\ge e).
$$
In particular $(U/2,3U/5]$ contains a verified zero. The main term increases there by at least $(U/(20\pi))\log(U/(4\pi))>2E(U)$ for every $U\ge3\cdot10^{12}$. Its atom $y_*$ lies strictly between $2.7/B$ and $4/B$. If $S\le U/4$, then $j/p\le B/16$, so Bernoulli's inequality gives $(1-y_*)^{j/p}\ge 1-(B/16)y_*>3/4$. The contribution of that zero exceeds $(2/B)^p$. [Bellotti and Wong, explicit bound for the zero-counting function](https://doi.org/10.1090/mcom/4133)

Above $U$, $|y|<1/B$ and $|1-y|<1$. Also $|y|\le2\Re y$ by the argument bound, and this holds for the verified atoms too. Summing over positive ordinates with multiplicity gives $\sum |y|\le 2wb_0<9$ by the first Euler moment enclosure. Consequently the entire unverified contribution has modulus at most $9/B^{p-1}$. Since $2^p>2^U>9B$ for $p>U\ge3\cdot10^{12}$, the one verified zero proves strict positivity for $S\le U/4$. [Euler moment enclosures](euler_moment_certificate.json)

**Zeros near the maximum.** It remains to treat $U/4<S\le U-8$ and $p>U$. Set
$$
H=S/\sqrt p,\qquad R=\max(4,H),\qquad q=R^2/H^2\ge1,\qquad M=h(S).
$$
Here $H$ is the width scale of the real kernel about its maximum, and $R/S<0.001$. If $H\le8$, count the zeros in $(S-R,S+R]$. If $H>8$, use $(S-R,S]$. Each interval lies below or at $U$ and contains at least $0.03 R\log S$ zeros. Indeed on $[0.999S,1.02S]$ the explicit bound above gives $E(v)<0.44\log S$, and the derivative of the counting main term lies between $0.147\log S$ and $0.17\log S$ since $S>7.5\cdot10^{11}$. The lower counts follow by using interval length $2R$ for $R\ge4$ or length $R$ for $R>8$, respectively. The same estimates give at most $R\log S$ zeros in any interval of length $R$ in this range.

Write $G(z)=\log y(z)+(S^2/w)\log(1-y(z))$, choosing the logarithms real on the positive real axis and continuing them locally. Then
$$
G'(z)=\frac{2(S^2-z^2)}{z(w+z^2)},\qquad G'(S)=0.
$$
For $|t-S|\le R$ on the real axis this gives $|G'(t)|\le4.2|t-S|/S^2$. Hence the verified zeros just counted contribute at least
$$
0.03 M R\log S\,e^{-2.1q}. \tag{7}
$$

**Sign and size of the upper tail.** Any unverified ordinate satisfies $t>U\ge S+8$. If $H\le4$, all ordinates through $S+2R$ are therefore verified. For $H>4$, $R=H$ and the terms with $S\le t\le S+2R$ still have positive real part. To see this, integrate $G'$ vertically from $t$ to $z$. On this segment, $|z|\ge t$, $|w+z^2|\ge t^2$, $|z+S|\le2.1t$ and $|z-S|\le t-S+1/2$. Thus
$$
|p\Im G(z)|\le\frac{2.1(t-S+1/2)}{H^2}
\le 2.1\left(\frac24+\frac{1}{32}\right)<\frac{\pi}{2}.
$$

For all $t\ge S$ put $u=\sqrt{t^2+\delta^2}$. The modulus identity (5) gives
$$
\log\frac{|h(z)|}{M}
=p[G(u)-G(S)]-\frac{p+j}{2}
  \log\left(1-\frac{4w\delta^2}{(w+u^2)^2}\right).
$$
The logarithmic correction is at most $2/H^2$. Indeed $0\le a=4w\delta^2/(w+u^2)^2\le w/(w+S^2)^2<1/2$, so $-\log(1-a)\le2a$ and $(p+j)a\le p/(w+S^2)$. Also $G(u)\le G(t)$ by monotonicity. On $[S,1.01S]$ the formula for $G'$ gives $-G'(t)\ge3.6(t-S)/S^2$. Therefore
$$
\frac{|h(z)|}{M}\le
\exp\!\left(\frac{2-1.8(t-S)^2}{H^2}\right)\qquad(S\le t\le1.01S).
$$
Partition $(S+2R,1.01S]$ into intervals $(S+kR,S+(k+1)R]$, truncating the last interval. Each contains at most $R\log S$ zeros by the count above. Since $2/H^2\le q/8$, their total modulus divided by $MR\log S$ is at most
$$
e^{q/8}\sum_{k\ge2}e^{-1.8k^2q}
\le \frac{e^{-(7.2-1/8)q}}{1-e^{-9q}}<0.01e^{-2.1q}
\qquad(q\ge1). \tag{8}
$$

Finally, for $t\ge1.01S$ use $G(u)\le G(1.01S)$ and the same correction to obtain $(|h(z)|/M)^{1/p}\le e^{-0.00017}$. Retain one factor for summation. Since $|1-y|<1$, $\sum |y|<9$ and $M^{1/p}\ge w/[e(w+S^2)]$, the total modulus in this range divided by $M$ is at most
$$
\frac{9e(w+S^2)}{w}\, e^{-0.00017(p-1)}
<0.01 R\log S\,e^{-2.1q}. \tag{9}
$$
For the last inequality, $p>U\ge S>7.5\cdot10^{11}$ gives $2\log S+5<0.0001p$ and $2.1q+5<0.00001p$ using $q=\max(1,16p/S^2)$. The bound on $M^{1/p}$ follows from $(1+w/S^2)^{S^2/w}\le e$. Equations (8) and (9) cost less than the verified contribution (7). All remaining summands have nonnegative real part, proving the all-degree cone.

For a fixed verified height the cone reaches a fixed slope, whereas the unconditional large-$j$ estimate above starts at order $p^2/\log\log p$. The companion argument treats the intervening indices using weighted prime sums and auxiliary quadratic characters. [All-degree positivity](prime_sum_positivity.md) · [Fixed-slope criterion](prime_moment_operator.md#positivity-on-cones-suffices)
