# A mean square of ordinary prime powers for all slopes

Fix $X\ge1$ and write $u_n=\log n$. Form the finite sum
$$
 A_X(T)=\sum_{2\le n\le e^{3X}} a_n\cos(Tu_n),\qquad
 a_n=\frac{\Lambda(n)}{\sqrt n}\exp[-u_n^2/(4X)].
$$
Remove the explicit pole term and take a mean square
$$
 B_X(T)=2\sqrt{\pi X}\,e^{X(1/4-T^2)}\cos(XT),\qquad
 E_X=\frac1{\sqrt\pi}\int_{\mathbb R}e^{-T^2}|A_X(T)-B_X(T)|^2\,dT.
$$
This quantity uses only ordinary prime powers and elementary functions. The following limit measures exactly how far zeta zeros extend from the critical line:
$$
 \boxed{\displaystyle \lim_{X\to\infty}\frac{\log(1+E_X)}{2X}
 =\sup_{\zeta(\rho)=0,\ 0<\Re\rho<1}|\Re\rho-1/2|^2.} \tag{1}
$$
Thus a subexponential upper bound for $1+E_X$ along **any unbounded sequence** of $X$ would give positivity at every fixed slope for the [untwisted moment operator](prime_moment_operator.md#positivity-on-cones-suffices). The classical zero-free region gives $E_X\ll\exp(X/2-cX/\log(2+X))$. A positive series expansion below reduces the remaining estimate to a one-sided bound for single prime sums. The subexponential bound remains open.

## The finite arithmetic inequality

Gaussian integration evaluates $E_X$ as
$$
 \sum_{m,n} a_m a_n K(u_m,u_n)-2\sum_n a_n J_X(u_n)+D_X ,
$$
with the same finite cutoff and
$$
\begin{aligned}
 K(u,v)&=\tfrac12(e^{-(u-v)^2/4}+e^{-(u+v)^2/4}),\\
 J_X(u)&=\sqrt{\frac{\pi X}{1+X}}e^{X/4}
     \big(e^{-(u-X)^2/[4(1+X)]}+e^{-(u+X)^2/[4(1+X)]}\big),\\
 D_X&=\frac{2\pi X e^{X/2}}{\sqrt{1+2X}}
          (1+e^{-X^2/(1+2X)}).
\end{aligned}
$$
The diagonal $m=n$ is $O(X^{3/2})$. Indeed $0\le K(u,u)\le1$, $\Lambda(n)\le\log n$, and summation of $(\log n)^2 e^{-(\log n)^2/(2X)}/n$ over unit intervals in $\log n$ gives this bound. The arithmetic step still needed is a one-sided estimate on the off-diagonal sum after the two explicit main-term corrections. A bound $O_\epsilon(e^{\epsilon X})$ for every $\epsilon>0$ along one common unbounded sequence suffices. No individual estimate for $\psi(x)-x$ of square-root strength is part of this test.

## Proof of the growth formula

Write $\rho=1/2+\delta+i\gamma$, $z_\rho=\gamma-i\delta$, and use all nontrivial zeros with multiplicity. For
$$
 K_X(T)=\sum_\rho e^{-X(T-z_\rho)^2},\qquad
 G_X(T)=\frac1{2\pi}\int_{\mathbb R}e^{-X(t-T)^2}
       [\Re\psi_\Gamma(1/4+it/2)-\log\pi]dt ,
$$
where $\psi_\Gamma=\Gamma'/\Gamma$, the ordinary explicit formula gives
$$
 A_X(T)-B_X(T)=\sqrt{\pi X}\,[G_X(T)-K_X(T)]
               +O((1+X)e^{-3X/4}). \tag{2}
$$
Apply the even-test formula to the average of the Gaussians centered at $T$ and $-T$. The zero multiset and gamma density are symmetric. The Fourier transform gives $e^{-u^2/(4X)}\cos(Tu)\sqrt{\pi/X}$, and the two evaluations at $\pm i/2$ give the pole term. For the cutoff error group $\log n>3X$ into bins $[3X+k,3X+k+1]$. Each costs $O((1+X+k)e^{-3X/4-k})$ using $\Lambda(n)\le\log n$. This is uniform in $T$. [Explicit formula with the same normalization](prime_positivity_region.md#the-explicit-formula-and-its-normalization)

Put $\Delta=\sup_\rho|\delta|$. The zero count in each unit interval is $O(\log(2+|\gamma|))$. Consequently $|K_X(T)|\ll e^{X\Delta^2}\log(2+|T|)$ for $X\ge1$. Stirling's formula similarly bounds $\sqrt X\,|G_X(T)|\ll\log(2+|T|)$. These two bounds give the upper limit in (1), and prove (1) if $\Delta=0$.

For the lower limit, fix any off-line zero and take $T_0$ equal to its ordinate. Let $d=\max_\rho[\delta^2-(T_0-\gamma)^2]$. Then $d>0$. Only finitely many distinct zeros attain $d$, and the remaining exponents are separated from it. For $0\le h\le1$, expansion of the square gives
$$
 e^{-Xd}K_X(T_0+h/X)
 =e^{-h^2/X}\sum_{z\ \mathrm{maximizing}}
     m_z e^{-iX\Im((T_0-z)^2)}e^{-2h(T_0-z)}+o(1).
$$
The error is uniform in $h$. On a fixed bounded ordinate interval this follows from the strict gap. Outside a sufficiently large interval, Gaussian decay in $|\gamma-T_0|$ and the unit-interval count dominate even the extra factor $e^{2|T_0-\gamma|}$. The exponentials $h\mapsto e^{-2h(T_0-z)}$ are linearly independent on $[0,1]$, by differentiating at zero and using the Vandermonde determinant. Their Gram matrix therefore has a strictly positive least eigenvalue. The coefficient magnitudes $m_z$ are fixed, so the squared integral in $h$ stays bounded below for **every** sufficiently large $X$, including when the terms cancel at $T_0$ itself.

The weight $e^{-T^2}$ is positive near $T_0$. In (2) the factor $X$ in the squared norm cancels the interval length $1/X$, and the gamma and cutoff errors are bounded there after normalization. It follows that $E_X\gg_{T_0}e^{2Xd}$. Since $d\ge|\Re\rho-1/2|^2$ for the chosen zero, taking the supremum proves (1). This argument does not require a zero to attain $\Delta$.

There is a local version for each fixed bounded interval $I$ of positive length. With $E_X(I)=\int_I|A_X(T)-B_X(T)|^2\,dT$, one has
$$
 \lim_{X\to\infty}\frac{\log(1+E_X(I))}{2X}
 =\max\!\left(0,\sup_\rho\big[\delta^2-\operatorname{dist}(\gamma,I)^2\big]\right).
$$
For the upper bound keep the distance to $I$ in the zero sum, bounding one Gaussian factor by the summable unit-interval count. For a positive exponent the supremum is attained. Apply the preceding lower-bound argument at the nearest $T_0\in I$, taking an inward interval of length $1/X$ if $T_0$ is an endpoint. On $I=[k,k+1]$ with integer $k\ge1$, the pole term is exponentially small, so $A_X$ alone gives the same limit. Subexponential mean square for the finite prime cosine sum on each such interval, even on a sequence depending on $k$, would exclude every off-line zero there. The [small-height Euler enclosures](untwisted_cone.md#the-angular-bound-and-the-first-two-modes) handle $|\gamma|<1$. This version requires no common rate or cutoff sequence across frequency intervals.

For a particular $C$, a finite set of these local estimates suffices. To see this explicitly, use the first enclosed real mode $a\in(0.5459722,0.5459726)$ and set $h=0.5459722(1-0.5459726)^C$. Write $M=2S_1\ge\sum|y|$, using the angular bound on the modes. Choose an integer $P$ with $2^{P-1}>M/h$ and take $T_*>\max\{1,\sqrt{2w/h+1},P(1+C)\}$. If the local estimates hold for $[k,k+1]$, $1\le k\le\lceil T_*\rceil$, all possible nonreal modes have ordinate $t>T_*$. For those modes $|y|\le w/(w+t^2-1/4)<h/2$. When $p\ge P$ their total contribution in modulus is at most $M(h/2)^{p-1}<h^p$, whereas the known real mode contributes at least $h^p$. When $p<P$, the bounds $|\arg y|\le1/t$ and $|\arg(1-y)|\le |y|\,|\arg y|/(1-|y|)$ put the absolute phase of every term below $P(1+C)/T_*<1$. This gives all degrees of that cone. The size of $T_*$ here is a sufficient bound obtained from a single real mode.

The same Gaussian sums give a finite-dimensional test at each half-integer height. Its least eigenvalue separates the contribution of an off-line pair from all critical-line zeros, including those with larger scalar contributions. [Local prime matrix and its exact exponential rate](local_prime_matrix.md)

<a id="an-exact-prime-mean-square-on-the-band-from-1-to-100"></a>

## An exact prime mean square on the band from 1 to 117

The finite Euler certificate gives the asymptotic
$$
 \lim_{X\to\infty}\frac1{\sqrt X}\int_1^{117}|A_X(T)|^2\,dT
       =37\pi\sqrt{\pi/2}. \tag{3}
$$
The integer 37 comes from 29 sign changes on the unit mesh up to 100 and eight more on the quarter mesh from 100 to 117. All mesh endpoints have certified nonzero signs. Remove one real zero from each such interval. The [sixteenth-power budget](untwisted_cone.md#bounding-all-the-unobserved-off-line-contributions) puts every nonreal mode below $R=0.01695$ in modulus, and hence its positive ordinate above $117.5$ by $w(1/R-1)-1/4>(117.5)^2$. Every residual sixteenth power has positive real part, and their sum is less than $2R^{16}$.

In each mesh interval the count of residual real zeros, with multiplicity, is even. Indeed a real analytic function reverses sign precisely at its zeros of odd order, and the number already removed in the interval has the parity of the endpoint sign change. If there were any residual real zero through height 117, at least two residual entries there would each be at least $w/(w+117^2)>R$. Their two sixteenth powers alone would exceed the budget. Thus the 37 zeros are simple and exhaustive through 117. They all have ordinate above 1 by the first-mode enclosure.

Uniformly on $[1,117]$, all other zeros in (2) contribute $O(e^{-cX})$ to $K_X$ for some $c>0$. For nonreal zeros use the strict gap above $117.5$ supplied by the displayed rational inequality and $|\delta|\le1/2$. The other real zeros have positive distance from the interval by discreteness and nonvanishing at its endpoints. The zero count controls the tails. The pole term decays uniformly and $\sqrt X G_X$ is bounded. Each of the 37 interior real Gaussians contributes $\pi\sqrt{\pi/2}$ to the limit in (3), since its squared integral is asymptotic to $\sqrt{\pi/(2X)}$ before the $\pi X$ factor in (2). Distinct Gaussians have exponentially small overlaps. The bounded remainder has vanishing contribution after division by $\sqrt X$, by Cauchy–Schwarz.

There are also intervals of unbounded height and positive total density on which the normalized integral tends to $\pi\sqrt{\pi/2}$, the contribution of one simple critical-line zero. [Spacing argument and local prime mean square](prime_positivity_region.md#selecting-intervals-by-the-negative-contribution)

The local growth formula explains why this precise estimate does not propagate automatically to the next frequency band. A conjugate pair at ordinate $\gamma$ has positive local exponential rate only within distance $|\delta|$ of that ordinate.

## How much cancellation follows from the primes?

The classical prime number theorem $\psi(x)-x\ll x\exp(-c\sqrt{\log x})$ gives, for some $c_1>0$,
$$
 E_X\ll (1+X)^3\exp(X/2-c_1\sqrt X). \tag{4}
$$
In particular $E_X=o(D_X)$, so the signed subtraction removes the leading uncentered mean square. To see the size of the remaining bound, use the full sum in (2). The Gaussian cosine transform of $2\cosh(u/2)$ on $u\ge0$ is $B_X(T)$ when multiplied by the weight $e^{-u^2/(4X)}$. Its $e^{-u/2}$ component costs $O(1)$. For the $e^{u/2}$ component, subtract $dx$ from $d\psi(x)$ and integrate by parts with $x=e^u$. The boundary term at 1 is bounded. The remaining absolute error is at most a constant times
$$
 (1+|T|)\int_0^\infty(1+u/X)
    \exp\!\left[\frac X4-\frac{(u-X)^2}{4X}-c\sqrt u\right]du .
$$
For $u\ge X/2$ retain $e^{-c\sqrt{X/2}}$. Below $X/2$ the Gaussian supplies $e^{-X/16}$. Squaring and integrating against $e^{-T^2}$ gives (4). Its normalized exponential rate is still $1/4$ in (1), the value allowed by the full classical critical strip. [Classical prime number theorem with error term, §9.2](https://people.maths.ox.ac.uk/greenbj/papers/primenumbers.pdf)

A broader frequency average illustrates a second limit of diagonal estimates. Replace $e^{-T^2}/\sqrt\pi$ by $e^{-(T/H)^2}/(H\sqrt\pi)$. The prime-pair kernel then contains $e^{-H^2(u-v)^2/4}$. For $n/2\le m\le2n$ its row sum over $m$ is $O(1+n/H)$ by $|\log(m/n)|\ge|m-n|/(2n)$. Using $2a_na_m\le a_n^2+a_m^2$ on these pairs bounds their contribution by $O(\sum a_n^2+H^{-1}\sum n a_n^2)$. The latter numerator is $O((1+X)^3 e^{X/2})$ by summing $u^2e^{u-u^2/(2X)}$ in log bins. Pairs outside that range cost $O(e^{-cH^2}(\sum a_n)^2)$. The same bounds hold for the reflected kernel since $u,v\ge0$.

Taking $H=e^{X/2}$ now gives a polynomial bound for the broadened prime mean square, including the subtracted pole term by direct Gaussian integration. But the lower-bound contribution of any one fixed zero is also divided by $H$. Its guaranteed size becomes $e^{(2d-1/2)X}$, and $d\le1/4$ throughout the classical strip. This choice of frequency average loses the ability to exclude even a single off-line zero by that lower bound. The needed cancellation in (1) is at the original frequency scale.

## A one-sided test on individual prime sums

For integers $k\ge0$, define the even weight $f_k$ and the signed prime sum $P_k$ by
$$
 f_k(u)=e^{-u^2/4}\frac{(u^2/4)^k}{k!},\qquad
 P_k=\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}f_k(\log n)
       -\int_0^\infty 2\cosh(u/2) f_k(u)\,du .
$$
For $k\ge1$ the weight on $u\ge0$ peaks at $2\sqrt k$. One can stop the prime sum at $\log n=4\sqrt k$ with an absolute error $O(e^{-k})$. Indeed beyond this point $(\log f_k)'=2k/u-u/2\le-3\sqrt k/2$, and Stirling's inequality gives $f_k(4\sqrt k)\ll k^{-1/2}(4e^{-3})^k$. The mass of $\Lambda(n)/\sqrt n$ in a unit log interval starting at $u$ is $O((1+u)e^{u/2})$. Summing the resulting geometric bound proves the assertion. The continuous term is the explicit number
$$
 \frac{2\sqrt\pi}{4^k k!}
 \left.\frac{d^{2k}}{da^{2k}}e^{a^2}\right|_{a=1/2}.
$$

Write $x_+=\max(x,0)$ and $\Delta=\sup_\rho|\Re\rho-1/2|$. Then
$$
 \boxed{\displaystyle
 \limsup_{k\to\infty}\frac{\log(1+(P_k)_+)}{2\sqrt k}
 =\limsup_{k\to\infty}\frac{\log(1+(-P_k)_+)}{2\sqrt k}
 =\Delta .} \tag{5}
$$
In particular, proving just $P_k\le M_\epsilon e^{\epsilon\sqrt k}$ for each $\epsilon>0$ gives the full cone at every fixed slope. The finite cutoff above gives the same criterion.

### The square expansion

Let $d\nu(u)$ on $[0,\infty)$ denote the difference of the discrete and continuous measures in $P_k$, and let $A_X^\infty$ include all prime powers. Set $0<r<1$, $X=(1-r)^{-1}$ and $H=\sqrt r$. The Gaussian cosine integral gives
$$
 \frac1{H\sqrt\pi}\int_{\mathbb R} e^{-(T/H)^2}
         |A_X^\infty(T)-B_X(T)|^2\,dT
   =\sum_{k\ge0}\frac{4^k}{\binom{2k}{k}} P_k^2 r^{2k}
   =:\mathcal E(r). \tag{6}
$$
Indeed the double integral against $d\nu(u)d\nu(v)$ has kernel
$e^{-(u^2+v^2)/4}\cosh(ruv/2)$. Expand the hyperbolic cosine and integrate each power. Absolute convergence against the total variation measures follows by bounding the kernel by $e^{-(1-r)(u^2+v^2)/4}$. Near $r=1$ the normalized frequency weight is bounded above by a constant times $e^{-T^2}$ and below on each fixed compact interval by a positive constant. The upper and lower proofs of (1) therefore give
$$
 \lim_{r\uparrow1}(1-r)\log(1+\mathcal E(r))=2\Delta^2 .
$$
Removing the cutoff in (2) costs $O((1+X)e^{-3X/4})$ in the weighted norm.

For a nonnegative sequence $c_k$ with $b=\limsup\log(1+c_k)/\sqrt k<\infty$, the elementary Laplace estimate is
$$
 \limsup_{t\downarrow0}t\log\!\left(1+\sum_{k\ge0}c_ke^{-tk}\right)=b^2/4 .
$$
For the upper bound complete the square in $(b+\epsilon)\sqrt k-tk$. Summing the resulting Gaussian costs only a power of $1/t$, by comparison with its integral on the two sides of its maximum. For the lower bound when $b>0$, keep a single term on a subsequence with $\log c_k\ge(b-\epsilon)\sqrt k$ and choose $t=(b-\epsilon)/(2\sqrt k)$. The lower bound for $b=0$ is immediate. The estimate applies to (6) with $t=-2\log r$. Here the central binomial factor has polynomial growth and $\log(1+|P_k|)=O(\sqrt k+\log(2+k))$. The latter bound follows from $f_k(u)\ll k^{-1/2}e^{-(u-2\sqrt k)^2/4}$ on $u\ge0$ and the unit-interval mass bound. Thus $\limsup\log(1+|P_k|)/\sqrt k=2\Delta$.

To recover both signs, sum the unsquared coefficients. The exponential series gives
$$
 \sum_{k\ge0}P_k r^k=\int_0^\infty e^{-(1-r)u^2/4}\,d\nu(u)
 =A_X^\infty(0)-B_X(0)=O(1)\qquad(r\uparrow1).
$$
For the last equality use (2) at $T=0$. The gamma term is bounded after multiplication by $\sqrt X$, and the certified gap around ordinate zero makes $\sqrt X K_X(0)$ exponentially small. The positive and negative parts of the Abel sum therefore differ by a bounded quantity. Their logarithmic limsup rates in the Laplace estimate are equal, so the two coefficient sequences have equal rates. Their maximum gives (5).

### A single arithmetic progression and ordinary primes suffice

Fix integers $q\ge1$ and $0\le a<q$. Both equalities in (5) hold with the limsup restricted to $k\equiv a\bmod q$. To see this for the squared coefficients, let
$$
 L(z)=\sum_{k\ge0}\frac{4^k}{\binom{2k}{k}}P_k^2 z^k .
$$
At $z=r^2$ the double-integral kernel in (6) is $e^{-(u^2+v^2)/4}\cosh(\sqrt z\,uv/2)$. As $z$ approaches any fixed root of unity other than $1$ radially, $|\Re\sqrt z|$ stays strictly below 1. Thus the integral stays bounded by Gaussian decay against both total variation measures. The roots-of-unity filter now gives, as $s\uparrow1$,
$$
 \sum_{k\equiv a\bmod q}\frac{4^k}{\binom{2k}{k}}P_k^2 s^k
 =\frac1q L(s)+O_q(1).
$$
If $\Delta>0$ the first term has the full exponential growth in (6). For $\Delta=0$ the global upper bound suffices. The same filter on the unsquared series uses the kernel $e^{-(1-z)u^2/4}$. It is integrable at each nontrivial root of unity, and at $z\uparrow1$ the signed sum is bounded as proved above. The two signs therefore have equal limsup rates on this progression as well.

In fact, define the finite sum over primes
$$
 Q_k=\sum_{\substack{p\ {\rm prime}\\\log p\le4\sqrt k}}
        \frac{\log p}{\sqrt p} f_k(\log p)
        -\frac{2\sqrt\pi}{4^k k!}
          \left.\frac{d^{2k}}{db^{2k}}e^{b^2}\right|_{b=1/2}.
$$
Then $Q_k=P_k+O(k^{-1/2})$ for $k\ge1$. For prime squares use the elementary Chebyshev bound $\sum_{p\le x}\log p\ll x$. On any unit interval in $2\log p$, the sum of $\log p/p$ is $O(1)$. Multiplication by the Gaussian bound for $f_k$ and summation over the intervals gives $O(k^{-1/2})$. Higher powers cost at most $\|f_k\|_\infty\sum_{p}\sum_{m\ge3}(\log p)p^{-m/2}\ll k^{-1/2}$. The finite cutoff contributes $O(e^{-k})$.

Consequently, for any **one** fixed progression, (5) gives the exact one-sided growth exponent for $Q_k$. An upper bound $Q_k\le M_\epsilon e^{\epsilon\sqrt k}$ on that progression for every $\epsilon>0$ would prove positivity for every fixed slope. Establishing that bound on even one progression remains open.

### An unconditional estimate for the signed sums

Put $h_k(z)=\int_{\mathbb R}f_k(u)e^{izu}\,du$. Uniformly for $k\ge1$, $\gamma\in\mathbb R$ and $|\delta|\le1/2$,
$$
 |h_k(\gamma-i\delta)|\ll\frac{1+|\gamma|}{\sqrt k}
          e^{2|\delta|\sqrt k-\gamma^2/2}. \tag{7}
$$
Shift the contour by $ib\,\mathrm{sgn}(\gamma)$, with $b=|\gamma|$. The Gaussian times a polynomial permits the shift, and $|f_k(u+ib)|=e^{b^2/2} f_k(\sqrt{u^2+b^2})$. For $v>0$ one has $(\log f_k(v))''\le-1/2$, so the Gaussian bound about $2\sqrt k$ used above follows from Stirling's inequality. Multiplying that bound by $e^{|\delta|v}$ and completing the square costs a factor $e^{2|\delta|\sqrt k+\delta^2}$. For $|u|\le b$ use the supremum over $v$. For $|u|>b$ substitute $v=\sqrt{u^2+b^2}$ with $|du/dv|\le\sqrt2$ and integrate the Gaussian. The frequency factor $e^{-b|\gamma|}$ then gives (7).

With $\Omega(t)=\Re(\Gamma'/\Gamma)(1/4+it/2)-\log\pi$, the same even explicit formula gives
$$
 P_k=\frac1{4\pi}\int_{\mathbb R}h_k(t)\Omega(t)\,dt
            -\frac12\sum_\rho h_k(\gamma-i\delta).
$$
The gamma term is $O(k^{-1/2})$ by (7). If all zeros through ordinate $U\ge2$ lie on the line, (7) and the unit-interval zero count give, with an absolute implied constant,
$$
 |P_k|\ll k^{-1/2}\big[1+(1+U)^3 e^{\sqrt k-U^2/2}\big]. \tag{8}
$$
For the tail, group $|\gamma|$ in $[U+j,U+j+1)$ and use $|\delta|\le1/2$. The finite Euler calculation in this note supplies $U=117$. For example (8) gives the $k^{-1/2}$ bound through $k=40{,}000{,}000$, since $\sqrt k-117^2/2<-519$ there. More generally the implied constant in the $k^{-1/2}$ bound can be chosen uniformly in $U$ when $2\sqrt k\le(1-\eta)U^2$ for fixed $\eta>0$.

A direct estimate on the prime sum shows where cancellation is lost. Set $\vartheta(x)=\sum_{p\le x}\log p$ and integrate $x^{-1/2}f_k(\log x)$ against $d(\vartheta(x)-x)$. This differs from $Q_k$ by $O(k^{-1/2})$, since the discarded continuous term has the factor $e^{-u/2}$ and the prime cutoff error is exponentially small. Integrating by parts and inserting the classical prime number theorem bounds the absolute error by a constant times
$$
 \int_0^\infty e^{u/2-c\sqrt u}\big(f_k(u)+|f'_k(u)|\big)\,du .
$$
Here $f'_k(u)=(u/2)(f_{k-1}(u)-f_k(u))$. On $u\ge\sqrt k$ this saves $e^{-c k^{1/4}}$. On the complement the Gaussian bound about $2\sqrt k$ gives exponential decay in $k$ for large $k$. Completing the square in the remaining integral yields $|Q_k|\ll\exp(\sqrt k-c_1 k^{1/4})$ after absorbing polynomial factors. This use of absolute values retains the leading exponent $\sqrt k$ of the uncentered prime sum.

At unbounded $k$ the classical zero-free region and reflection give $|\delta|\le 1/2-a/\log(2+|\gamma|)$ for some $a>0$. Split (7) at $|\gamma|=2k^{1/4}$. Below the split retain the zero-free saving and sum the Gaussian in $\gamma$. Above it the Gaussian tail absorbs $e^{\sqrt k}$. Consequently for some $c>0$,
$$
 |P_k|\ll k^{-1/2}\exp\!\left(\sqrt k-\frac{c\sqrt k}{\log(2+k)}\right).
$$
The analogous improvement for (4) follows directly from (2). In $L^2(e^{-T^2}dT/\sqrt\pi)$ the norm of a single zero Gaussian equals
$(1+2X)^{-1/4}\exp(X\delta^2-X\gamma^2/(1+2X))$. For $X\ge1$ the ordinate coefficient is at least $1/3$. Split the zero sum at $|\gamma|=2\sqrt X$ and apply the same argument and the triangle inequality. Absorbing polynomial factors by decreasing the constant gives
$$
 E_X\ll\exp\!\left(\frac X2-\frac{c'X}{\log(2+X)}\right).
$$
Both estimates use the classical zero-free region for ordinary zeta. In (5) the upper bound still permits $\Delta=1/2$. Proving the one-sided subexponential estimate would require additional cancellation in the centered prime sums. [Classical zero-free region, Theorem 9.1](https://people.maths.ox.ac.uk/greenbj/papers/primenumbers.pdf#page=57)

### What a positive divisor square counts

One way to seek the upper bound for $Q_k$ is to majorize the primes by a positive quadratic form in divisibility indicators. There is a quantitative obstruction for this Gaussian weight even if the quadratic form is optimized against the exact integers. Write $X=e^{2\sqrt k}$, $R=\sqrt X$ and $w_k(n)=(\log n)n^{-1/2}f_k(\log n)$. For arbitrary vectors $v_d$ in a real or complex Hilbert space indexed by $1\le d\le R$, with $\|v_1\|\ge1$, put
$$
 J(n)=\left\|\sum_{d\mid n,\,d\le R}v_d\right\|^2.
$$
This includes every positive semidefinite quadratic form in these indicators, normalized to majorize 1 at primes above $R$. For all sufficiently large $k$, with an absolute implied constant,
$$
 \sum_{2\le n\le e^{4\sqrt k}} w_k(n)J(n)
   -\sum_{p\le e^{4\sqrt k}}w_k(p)\ \gg\ \frac{\sqrt X}{(\log X)^2}. \tag{9}
$$
To see the excess, take primes $p$ in $P=[0.70R,0.75R]$ and primes $q$ in $V=[1.10R,1.20R]$. Both sets have size comparable to $R/\log R$ by the prime number theorem. For $p\in P,\ q\in V$ the divisor vector at $pq$ is $v_1+v_p$. For distinct $p,p'\in P$ it is $v_1+v_p+v_{p'}$. All products are below $X$ and have $w_k(n)\gg X^{-1/2}$ by Stirling's formula at $\log n=2\sqrt k+O(1)$. Averaging each family and using convexity gives, with $v$ the mean of $v_p$ over $P$,
$$
 \|v_1+v\|^2+\|v_1+2v\|^2
 =5\|v+3v_1/5\|^2+\|v_1\|^2/5\ \ge 1/5 .
$$
These distinct semiprimes alone give the lower bound in (9). Primes above $R$ are already counted with weight at least one. Dropping the primes below $R$ costs $O(e^{-c k})$ from the Gaussian bound on $f_k$ for $\log p\le\sqrt k$. The direct prime number theorem estimate above gives $|Q_k|=o(\sqrt X/(\log X)^2)$. Thus this extra weight also exceeds the permitted error after subtraction of the continuous main term.

For fixed $0<\eta<1$, (9) also holds with divisors up to $D\le X^{1-\eta}$ whenever $\sum_{d\le D}\|v_d\|/d\le(\log X)^b$ for a fixed $b$. To prove this extension, put $V(n)=\sum_{d\mid n,d\le D}v_d$, let $\lambda(n)=(-1)^{\Omega(n)}$ be the Liouville function, and restrict to $I=[X,2X]$. On $I$, $w_k(n)\asymp X^{-1/2}$ and $|w'_k(n)|\ll X^{-3/2}$ for the real-variable extension. Complete multiplicativity and partial summation using $\sum_{m\le y}\lambda(m)\ll_A y/(\log y)^A$ give
$$
 \left\|\sum_{n\in I} w_k(n)\lambda(n)V(n)\right\|
 \ll_{A,\eta}\sqrt X(\log X)^{-A}\sum_{d\le D}\|v_d\|/d .
$$
Here $X/d\ge X^\eta$ for each inner sum. The prime terms have the common vector $-v_1$ and total scalar weight $\asymp\sqrt X/\log X$. The composite terms must cancel them up to a smaller error. Since $\sum_{n\in I}w_k(n)\ll\sqrt X$, Cauchy–Schwarz gives composite weight $\sum_{n\in I,\,n\ {\rm composite}} w_k(n)\|V(n)\|^2\gg\sqrt X/(\log X)^2$. Outside $I$ all primes above $D$ are counted, and the possible loss from primes below $D$ is $O_\eta(e^{-c_\eta k})$. The Liouville estimate used here is unconditional. [Humphries, *The Distribution of Weighted Sums of the Liouville Function*, Theorem 2.1](https://discovery.ucl.ac.uk/id/eprint/1569441/1/Humphries_the_distribution_of_weighted_sums_of_the_liouville.pdf)

The arithmetic sign that distinguishes these semiprimes appears in an exact identity. For $n\ge2$ set
$$
 L(n)=\sum_{d\mid n,\,d\le\sqrt n}\mu(d)
              \left(1-\frac{2\log d}{\log n}\right).
 \qquad
 \mathbf1_{\{n\ {\rm prime}\}}=\frac{\mu(n)^2-\mu(n)}2\,L(n)^2 .
$$
For squarefree $n$ with $\mu(n)=-1$, pair each divisor $d$ with $n/d$ in $-\sum_{d\mid n}\mu(d)\log d=\Lambda(n)$. Since $\mu(n/d)=-\mu(d)$ this gives $L(n)=\Lambda(n)/\log n$. For all other $n$ the parity factor vanishes. The identity removes the semiprimes exactly. Estimating the resulting signed divisor-square average to the required precision remains open.
