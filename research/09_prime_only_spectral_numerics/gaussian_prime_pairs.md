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
Thus a subexponential upper bound for $1+E_X$ along **any unbounded sequence** of $X$ would give positivity at every fixed slope for the [untwisted moment operator](prime_moment_operator.md#positivity-on-cones-suffices). The prime number theorem below gives a saving of $e^{-c\sqrt X}$ against the leading exponential. The subexponential bound remains open.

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

## An exact prime mean square on the band from 1 to 100

The finite Euler certificate gives the asymptotic
$$
 \lim_{X\to\infty}\frac1{\sqrt X}\int_1^{100}|A_X(T)|^2\,dT
       =29\pi\sqrt{\pi/2}. \tag{3}
$$
The integer 29 can be obtained entirely from the arithmetic enclosures. Each integer mesh endpoint from 0 to 100 has a certified nonzero sign, and 29 unit intervals change sign. Remove one real zero from each such interval. The [fourteenth-power budget](untwisted_cone.md#bounding-all-the-unobserved-off-line-contributions) puts every nonreal mode below $R=0.0232$ in modulus, and hence its positive ordinate above $100.5$ by $w(1/R-1)-1/4>(100.5)^2$. Every residual fourteenth power has positive real part, and their sum is less than $2R^{14}$.

In each mesh interval the count of residual real zeros, with multiplicity, is even. Indeed a real analytic function reverses sign precisely at its zeros of odd order, and the number already removed in the interval has the parity of the endpoint sign change. If there were any residual real zero through height 100, at least two residual entries there would each be at least $w/(w+100^2)>R$. Their two fourteenth powers alone would exceed the budget. Thus the 29 zeros are simple and exhaustive through 100. They all have ordinate above 1 by the first-mode enclosure.

Uniformly on $[1,100]$, all other zeros in (2) contribute $O(e^{-cX})$ to $K_X$ for some $c>0$. For nonreal zeros use the strict gap above $100.5$ supplied by the displayed rational inequality and $|\delta|\le1/2$. The other real zeros have positive distance from the interval by discreteness and nonvanishing at its endpoints. The zero count controls the tails. The pole term decays uniformly and $\sqrt X G_X$ is bounded. Each of the 29 interior real Gaussians contributes $\pi\sqrt{\pi/2}$ to the limit in (3), since its squared integral is asymptotic to $\sqrt{\pi/(2X)}$ before the $\pi X$ factor in (2). Distinct Gaussians have exponentially small overlaps. The bounded remainder has vanishing contribution after division by $\sqrt X$, by Cauchy–Schwarz.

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
