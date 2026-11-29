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
