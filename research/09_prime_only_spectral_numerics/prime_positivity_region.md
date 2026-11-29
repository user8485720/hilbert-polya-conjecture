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

Keep $w=961/4$. There is an open set of slopes $\mathcal C\subset(1,\infty)$ of positive lower asymptotic density and constants $0<k_1<k_2$ with the following property. For $p\ge1$, $c=j/p\in\mathcal C$ and $S=\sqrt{wc}$,
$$
 d_{p-1,j}>0 \quad\text{if}\quad
 p\le k_1 S^2\log^2 S \quad\text{or}\quad p\ge k_2 S^2\log^2 S .
$$
In particular there are open intervals at arbitrarily large slopes on which all sufficiently high rows are strictly positive. Positive lower density means $\liminf_{Y\to\infty}|\mathcal C\cap[1,Y]|/Y>0$, with length in the slope variable. On these intervals the remaining degrees lie within a fixed factor of $S^2\log^2 S$. The proof uses unconditional spacing and density estimates for ordinary zeta. It does not give every slope below any one of these intervals.

### Counting separated ordinates

Let $N(X)$ count all nontrivial zeros of positive ordinate at most $X$, with multiplicity. Set $h=2\pi/(6\log X)$, $e=1/200$ and $b=1/100$. The intermediate count in Lamzouri's proof of Proposition 2.1 gives a set of $d$ simple critical-line ordinates, each separated by more than $2h$ from every other simple critical-line ordinate through $X$, with
$$
 d-r-q\ \ge\ (A-o(1))N(X),\qquad
 A=\tfrac52-\tfrac32\left(\tfrac12+\tfrac1{\sqrt2}\cot(1/\sqrt2)\right)>0.5087 .
$$
Here $r$ counts distinct repeated critical-line ordinates and $q$ counts distinct off-line pairs reflected across the line in the upper half-plane through $X$. Specifically, use the set in (2.8), the inequality immediately following (2.28) in version 2, and Lemma 3.1 with $\tau=1/6$ as justified in §3.1. Lemma 3.2 gives Conrey's bound $\sum_{0<\gamma\le X,\,\beta>1/2}(\beta-1/2)\le(0.0806+o(1))X$, counting multiplicities. These estimates concern zeta itself. [Lamzouri, §§2.1, 3.1 and 3.3](https://arxiv.org/html/2610.26841v2)

For each off-line pair at ordinate $\gamma$ with $\delta=|\beta-1/2|$, remove centers within $(1+e)\delta+bh$ of $\gamma$. Spacing bounds the number removed by $1+b+(1+e)\delta/h$ per distinct pair. Also remove centers within $bh$ of a repeated real ordinate, at most one per such ordinate. Since $q\le N(X)/2$ and $N(X)\sim X\log X/(2\pi)$, the surviving fraction is at least
$$
 A-b/2-6(1+e)\,0.0806-o(1)>0.0176-o(1).
$$
Retain only $X/500<t_0<X-2$. The zero count discards at most $(0.002+o(1))N(X)$ further centers. For each remaining $t_0$ take the closed interval $I_0=[t_0-bh/4,t_0+bh/4]$. It contains exactly one zero ordinate, the simple zero at $t_0$. Every off-line pair, including those above $X$, satisfies
$$
 d_0=|\gamma-t_0|>(1+e)\delta+bh . \tag{6}
$$
For pairs above $X$ this follows from $t_0<X-2$ and $\delta\le1/2$.

There is already an exact consequence for the primes. For each of these fixed intervals, with $A_Y(v)=\sum_{n\le e^{3Y}}\Lambda(n)n^{-1/2}e^{-(\log n)^2/(4Y)}\cos(v\log n)$,
$$
 \lim_{Y\to\infty} Y^{-1/2}\int_{I_0}|A_Y(v)|^2\,dv
     =\pi\sqrt{\pi/2}.
$$
Indeed (6) puts every off-line ordinate farther than $\delta$ from the interval, with a positive margin. In the Gaussian explicit formula only the one interior real zero contributes to the normalized limit. The remaining real zeros have positive distance from the interval, the gamma term is bounded on it, and the unit-interval zero count controls the tails. Here $Y$ tends to infinity after fixing $I_0$. [Gaussian explicit formula and normalization](gaussian_prime_pairs.md#proof-of-the-growth-formula)

### Magnitude and sign of a single contribution

For $S\in I_0$ write $c=S^2/w$, $y(z)=w/(w+z^2)$ and $H_S(z)=|y(z)|\,|1-y(z)|^c$. The positive term from $t_0$ equals $H_S(t_0)^p$. There are constants $\kappa>0$ and $q_0<1$, independent of the center and degree, such that for every off-line mode $z=\gamma-i\delta$ and large $X$,
$$
 \frac{H_S(z)}{H_S(t_0)}
 \le
 \begin{cases}
  \exp[-\kappa(d_0^2+h^2)/S^2],&S/2\le\gamma\le2S,\\
  q_0,&\text{otherwise}.
 \end{cases} \tag{7}
$$
To check this, set $L(v)=\log H_S(v)$ on the positive real axis and $u=\sqrt{\gamma^2+\delta^2}$. Direct differentiation and the modulus identity (5) give
$$
 L'(v)=\frac{2(S^2-v^2)}{v(w+v^2)},\qquad
 \log H_S(z)=L(u)-\frac{1+c}{2}\log\left(1-\frac{4w\delta^2}{(w+u^2)^2}\right).
$$
For bounded $|\gamma-S|$, Taylor expansion at $S$ gives $L(S)+2[\delta^2-(\gamma-S)^2]/(w+S^2)$ with error $O((|\gamma-S|+\delta)^3/S^3)$. This also follows by expanding the analytic logarithm of $y(z)(1-y(z))^c$ at $S$, where its first derivative vanishes. Subtract the corresponding expression for $t_0$. By (6),
$$
 (\gamma-S)^2-(t_0-S)^2-\delta^2
 \ge d_0^2-\tfrac12 bh\,d_0-\frac{(d_0-bh)^2}{(1+e)^2}
 \gg_e d_0^2+(bh)^2 .
$$
For the last inequality divide by $d_0^2$ and minimize the concave quadratic in $bh/d_0\in[0,1]$ at its endpoints. The Taylor error is smaller uniformly, even when $d_0$ tends to zero.

Throughout $S/2\le\gamma\le2S$, integration of $L'$ gives $L(S)-L(u)\gg(u-S)^2/S^2$, while the logarithmic correction is $O(\delta^2/S^2)$. This proves (7) for $|\gamma-S|$ above a sufficiently large fixed constant as well. For $\gamma>2S$ the real loss is bounded below by a positive constant and the correction is $O(S^{-2})$. For $\gamma<S/2$ and $u$ above a large fixed constant, integration of $L'$ from $u$ to $3u/2$ gives a loss $\gg S^2/u^2$, compared with a correction $O_w(S^2\delta^2/u^4)$. On the remaining compact set $|1-y(z)|$ is uniformly below 1 because $w>1/2$, whereas $H_S(t_0)\asymp S^{-2}$. This proves the second line of (7).

Write $H=S/\sqrt p$ for the frequency width. For a comparable ordinate $S/2\le\gamma\le2S$, a negative real part also requires
$$
 d_0\delta\ \ge c_0 H^2 \tag{8}
$$
for an absolute $c_0>0$ at this fixed $w$. Indeed the logarithmic derivative in the complex variable is $2(S^2-z^2)/(z(w+z^2))$. Integrating it vertically from $\gamma$ to $\gamma-i\delta$ bounds the absolute phase of the $p$th power by $O(p\delta(|\gamma-S|+\delta)/S^2)$. Equation (6) bounds this by $O(d_0\delta/H^2)$. A negative real part requires absolute phase at least $\pi/2$.

### Degrees above and below the spacing scale

All estimates below are relative to the positive contribution $H_S(t_0)^p$. The noncomparable ordinates cost $O(S^2 q_0^{p-1})$ by (7), since $\sum|y(z)|<\infty$ and $|1-y(z)|<1$. This tends to zero uniformly for $p\ge S^2$. For $p\le S^2$ the direct prime estimate at the start of this note already gives positivity for large $X$. Indeed $j=pS^2/w\ge p^2/w$, which lies in its uniform range as $p\to\infty$, and its fixed-degree statement handles the finitely many smaller $p$.

First take $p\ge K S^2\log^2 X$, with $K\ge1$. For comparable off-line ordinates (7) bounds their total modulus relative to the positive term by
$$
 e^{-c_1 K}\sum_{0<\gamma\le3X}\exp[-c_2(\gamma-t_0)^2\log^2 X].
$$
The constants absorb $h\log X=\pi/3$. The sum over the separated centers of the last Gaussian is $O(1)$ for each $\gamma$. Summing first over centers therefore costs $O(N(X))$, counting zeros with multiplicity. By choosing $K$ large, fewer than $0.002N(X)$ centers can have the displayed bound above $1/2$. The same selection works for every $S\in I_0$ and all those degrees.

For the other range let $p\ge S^2$ and $H\ge M/\log X$. By (7) and (8), any comparable mode with negative real part costs at most
$$
 \exp[-c_3 d_0/\delta]\,
 \mathbf1_{\{d_0\delta\ge c_0 M^2/\log^2 X\}} .
$$
Summing this bound over separated centers for one zero gives
$O((1+\delta\log X)\exp[-c_4 M^2/(\delta\log X)^2])$. To see this, retain half the exponential to impose the distance cutoff and sum the other half over intervals of length $2h$. Selberg's ordinary zeta density theorem gives at most $O(N(X)e^{-c_5 m})$ zeros through $3X$ with $\delta\log X\ge m$ for $m\ge1$, using reflection for the left half of the strip. The total for $0<\delta\log X<1$ is $O(N(X)e^{-c_4M^2})$. Grouping the rest into unit bins and summing the convergent exponential majorant shows that the total over all zeros and centers is $o_{M\to\infty}(1)N(X)$ uniformly for large $X$. Choose $M$ large and discard fewer than $0.002N(X)$ centers to make the negative contribution at most $1/2$ on every remaining interval. Adding the negligible noncomparable tail leaves a strictly positive sum. [Selberg's density bound and an explicit version by Simonič](https://arxiv.org/abs/1910.08274)

More than $0.01N(X)$ centers remain for all sufficiently large $X$. Their disjoint intervals have length $bh/2$ and total length $\gg X$. Mapping their interiors by $S\mapsto S^2/w$ gives total slope measure $\gg X^2/w$, since $S\gg X$ there. Take their union over large $X$ (integer $X$ suffices). This proves the lower density assertion by taking $X$ just below $\sqrt{wY}$. Finally $\log S/\log X\to1$ uniformly on these intervals, so the two degree bounds give the asserted constants $k_1,k_2$. The method leaves both the intervening degrees on these intervals and the slopes outside them unresolved.

The middle band resolves horizontal and vertical distances of order $h$. To see precisely what separation alone permits, set $S=t_0$, take $p h^2/S^2\to\lambda>0$ and use $j$ nearest to $pS^2/w$. For a mode $z=t_0+h(u-iv)$ with fixed $u,v$, the analytic Taylor expansion used in (7) gives
$$
 \frac{y(z)^p(1-y(z))^j}{y(t_0)^p(1-y(t_0))^j}
       \longrightarrow \exp[-2\lambda(u-iv)^2].
$$
Rounding $j$ changes the ratio by $1+o(1)$. For example, one real center and one formal conjugate pair with $u=1.02$, $v=1$ meet (6), since $1.02>1+e+b$. At $\lambda=\pi/(4u)$ their combined normalized contribution tends to $1-2\exp[-\pi(u-1/u)/2]<0$. This three-mode calculation concerns the separation inequality. Whether the other zeta modes or additional arithmetic restrictions force a positive sum in the middle band remains open.

## What a verified finite height gives at all degrees

At $w=961/4$, set $U=3\cdot10^{12}$ and $B=U^2/w$. The following two regions also have $d_{p-1,j}>0$:

$$
1\le p\le U,\quad 0\le j\le BU,
\qquad\text{or}\qquad
p\ge1,\quad 0\le j\le Bp/16.
$$

The second region extends to arbitrarily high degree with an explicit slope $B/16>2.3\cdot10^{21}$. Both use the published verification that every zeta zero up to height $U$ lies on the line. The large-$j$ theorem above uses the explicit formula directly. [Platt and Trudgian, *The Riemann hypothesis is true up to* $3\cdot10^{12}$](https://arxiv.org/abs/2004.09765)

**Proof.** Write $z=t-i\delta$, where $t=\Im\rho>0$ and $\delta=\Re\rho-1/2$. In the zero sum for $w d_{p-1,j}$ each term is $y^p(1-y)^j$, with $y=w/(w+z^2)$. Below the verified height these terms are positive. Above it, the arguments of $y$ and $1-y$ have opposite signs and
$$
|\arg y|\le\frac{2t|\delta|}{w+t^2-\delta^2}\le\frac1t,\qquad
|\arg(1-y)|\le\frac{2wt|\delta|}{(t^2+\delta^2)^2+w(t^2-\delta^2)}\le\frac{w}{t^3}.
$$
These bounds follow by taking the absolute tangents, with positive real parts. Thus $|p\arg y+j\arg(1-y)|\le\max(p/t,jw/t^3)<1$ throughout the first region for $t>U$. The sum is real by reflection across the critical line, and each summand has positive real part.

For the second region, take one verified zero with $U/2<t\le3U/5$. Such a zero exists by the explicit zero count. At both endpoints the difference between $N(t)$ and $(t/(2\pi))\log(t/(2\pi e))$ has modulus less than $13$, whereas the main term increases by more than $10^{12}$ between them. The atom $y_*$ from this zero satisfies $2.7/B<y_*<4/B$. For $j\le Bp/16$, Bernoulli's inequality gives $(1-y_*)^{B/16}\ge1-(B/16)y_*>3/4$. The contribution from this single zero therefore exceeds $(2/B)^p$. [Bellotti and Wong, explicit bound for the zero-counting function](https://arxiv.org/abs/2412.15470)

For $t>U$ we have $|y|<1/B$, $|1-y|<1$ and $|y|\le2\Re y$. The last inequality follows from the argument bound, and it holds for the verified atoms as well. With all sums taken over positive ordinates and counted with multiplicity, $\sum |y|\le 2\sum\Re y=2wb_0<9$ by the first enclosed Euler moment. Thus the total modulus of the unverified contribution is at most $9/B^{p-1}$. For $p\ge80$, $2^p>9B$, so the chosen verified zero alone exceeds this bound. For $1\le p<80$ the first region applies. [Euler moment enclosures](euler_moment_certificate.json)

For growing $p$, the large-$j$ estimate starts at order $p^2/\log\log p$, and the finite-height estimate reaches a fixed multiple of $p$. The companion argument proves the signs at all intervening indices using weighted prime sums and auxiliary quadratic characters. The proof using only the untwisted sum would need cancellation beyond the bounds above. [All-degree positivity](prime_sum_positivity.md) · [Fixed-slope criterion](prime_moment_operator.md#positivity-on-cones-suffices)
