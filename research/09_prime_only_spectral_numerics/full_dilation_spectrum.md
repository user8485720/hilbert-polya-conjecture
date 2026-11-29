# The full spectrum of the arithmetic dilations

The dilation construction gives two commuting self-adjoint operators $H$ and $D$. They record the oscillation and the change in norm of the same translations. Every nontrivial zero $\rho$ contributes one joint eigenvector per unit of analytic multiplicity, with eigenvalues $(\Im\rho,\Re\rho-1/2)$. The Hilbert–Pólya assertion for this construction is **$D=0$**. A shift between two consecutive integers measures $D$ exactly, and the Liouville grading detects its positive spectral subspace. These statements use ordinary arithmetic shifts and the functional equation.

## A positive space retaining every mode

Use the seed, translations and spaces $K_j$ of the [arithmetic dilation construction](dilation_quotient.md#the-arithmetic-space). For a Dirichlet character $\chi$ use the seed with transform $r(s)L(s,\chi)$. Let $B_t=S_t^*$ initially for $t\ge0$. On each finite-dimensional translate span its restriction is a matrix exponential, so it extends uniquely to every real $t$. These extensions agree on common vectors.

For $0<a<1$ and $j\ge0$, take the finite-orbit vectors $f$ of $K_j$ satisfying
$$
 \sup_{t\in\mathbb R}e^{at}\|B_t f\|<\infty .
$$
Use the inner product
$$
 [f,g]_a=2a\lim_{T\to\infty}\frac1{2T}\int_{-T}^T
       e^{2at}\langle B_t f,B_t g\rangle\,dt .
$$
Complete each space and take their Hilbert direct sum over $(a,j)$. Define $D$ as multiplication by $a-1/2$ on each summand. Define $H$ as the generator of $U_t=e^{at}B_t$ in the convention $U_t=e^{itH}$. The parameter $a$ ranges over the whole interval in the definition. The arithmetic translate spaces determine which summands exist.

To identify them, use the constant-coefficient differential equation on each finite orbit. Its solutions are finite sums of polynomial multiples of $e^{-\bar\rho u}$. The bound at both ends of the time axis isolates exactly the exponentials with $\Re\rho=a$ and removes their nonconstant polynomial factors. This follows on each primary component separately, since its projection is a bounded polynomial in the generator on the finite span. Distinct ordinates are orthogonal in the displayed time mean, and the factor $2a$ gives each exponential norm one. Pairing with the translates of the first $j+1$ seeds selects a zero of order at least $j+1$. Thus a zero of order $m$ occurs once in each layer $0\le j<m$. The extra factor at $s=1$ in a nonprincipal seed and imprimitive Euler factors on $\Re s=0$ lie outside the range of $a$. The direct sum is separable.

The bounded operator $D$ and the strongly continuous unitary group $U_t$ commute. Stone's theorem gives self-adjoint $H$ on its generator domain. The unnormalized translations extend to bounded, invertible operators for each real $t$, with
$$
 B_t=e^{-(1/2+D)t}e^{itH}.
$$
In particular $1/2+D+iH$ is normal on the domain of $H$ and its eigenvalues are precisely the full nontrivial divisor. On the finite exponential sums the map $Jf(u)=e^{-u}\overline{f(-u)}$ uses their unique analytic extension in $u$. It sends the layer at $a$ to the layer at $1-a$ by the functional equation $\rho\mapsto1-\bar\rho$, preserving its multiplicity. The normalization of the mean makes $J$ antiunitary, with $JDJ^{-1}=-D$ and $JHJ^{-1}=H$. This reflection holds within each character, including a complex character. [Dirichlet functional equation](https://dlmf.nist.gov/25.15#E5)

## Reading both generators on one additive edge

On the integer carrier coprime to $q$, let $V_m e_n=e_{mn}$, $\Gamma e_n=\lambda(n)e_n$, and $U_\eta e_n=\eta(n)e_n$, as in the [graded shift construction](graded_prime_shifts.md). Take $q=1$ for zeta. Write $B(n)=B_{\log n}$. For finite $Y$ set
$$
 Q_Y=\sum_{\substack{n\le Y\\(n,q)=1}}B(n)B(n)^*,\qquad
 W_Y f=\sum_{\substack{n\le Y\\(n,q)=1}}
   \overline{\chi(n)}\, e_n\otimes B(n)^* Q_Y^{-1/2}f .
$$
The term $n=1$ gives $Q_Y\ge I$. The map $W_Y$ is an isometry. Write $\Phi_Y(A)=W_Y^*(A\otimes I)W_Y$, a unital completely positive compression. For the exact twist law, let $\mathbf h$ be the seed with one coordinate per invertible residue and let $M_\eta$ multiply those coordinates by $\eta$. Observing $M_\eta\mathbf h$ with $\chi$ gives the identical scalar seed as observing $\mathbf h$ with $\chi\eta$. Thus the two constructions give identical $B_t,H,D$ under this identification of their spaces, and at each finite cutoff
$$
 \Phi_{\mathbf h,\chi\eta,Y}(A)
 =\Phi_{M_\eta\mathbf h,\chi,Y}(U_\eta A U_\eta^*).
$$
This follows from the factor $\overline{\eta(n)}$ in the isometry for $\chi\eta$. It permits the different character observations of the original seed to have different spectra.

For $m=n+h\le Y$ with both endpoints coprime to $q$, put $E_{mn}=|e_m\rangle\langle e_n|$ and $P_n=E_{nn}$. The inverse of $\Phi_Y(P_n)$ exists for finite $Y$ since the growth parameters lie between zero and one. With $\ell=\log(m/n)$ the normalized edge is exactly
$$
 F_{mn}=\sqrt{m/n}\,\overline{\chi(m)}\chi(n)
          \Phi_Y(E_{mn})\Phi_Y(P_n)^{-1}
        =e^{-\ell D}e^{i\ell H}.
$$
Indeed the quotient of the two compression entries gives $B(m)B(n)^{-1}$ after removal of the character phase. Hence $D=-\log|F_{mn}|/\ell$ on the whole Hilbert space. The unitary polar factor is $e^{i\ell H}$. Its imaginary part divided by $\ell$ converges to $H$ on its domain as $n\to\infty$ with $h$ fixed. The finite-band error on $|H|\le T$ is at most $T^3\ell^2/6$. Grading the edge on its two sides by the spectral projections of $\Gamma$ selects the actual signs of $\lambda(n),\lambda(m)$. Every surviving parity channel has arbitrarily large such edges by the logarithmic two-point theorem. [Tao](https://arxiv.org/abs/1509.05422)

## How the Liouville grading detects displacement

Let $\zeta_q(s)=\prod_{p\nmid q}(1-p^{-s})^{-1}$ for real $s>1$. Two positive operators arise as strong limits,
$$
 A=\lim_{Y\to\infty}\Phi_Y(P_1),\qquad G=\lim_{Y\to\infty}\Phi_Y(\Gamma).
$$
On the layer $a=1/2+d$, both are zero for $d\le0$. For $d>0$ their values are
$$
 A=\zeta_q(1+2d)^{-1},\qquad
 G=\frac{\zeta_q(2+4d)}{\zeta_q(1+2d)^2}.
$$
Indeed $\Phi_Y(P_1)=Q_Y^{-1}$ and the grading is the ratio of $\sum\lambda(n)n^{-2a}$ to $\sum n^{-2a}$ over the available integers. For $2a>1$ both converge absolutely. For $2a\le1$ partial summation of $\sum_{n\le x,(n,q)=1}\lambda(n)=o_q(x)$ gives a vanishing ratio. The mean-zero assertion follows from the prime number theorem for Liouville and removal of the finitely many Euler factors at primes dividing $q$. Bounded convergence proves the strong limits. The grading thus detects the right half of the strip through a positive bias. Its reflection detects the left half.

In particular $G+JGJ^{-1}=g_q(|D|)$ where
$$
 g_q(d)=\prod_{p\nmid q}\frac{1-p^{-1-2d}}{1+p^{-1-2d}}\quad(d>0),
 \qquad g_q(0)=0 .
$$
This function is continuous and strictly increasing on $[0,1/2]$. For $q=1$ the operator inequalities
$$
 D^2\ \le\ G+JGJ^{-1}\ \le\ 4\zeta(2)D^2
$$
follow from $1/(s-1)\le\zeta(s)\le1+1/(s-1)$ at $s=1+2d$. There is also a criterion involving only addition. For zeta, $P_1=I-S_1S_1^*$ for the shift $S_1 e_n=e_{n+1}$. Therefore $\Phi_Y(S_1S_1^*)\to I$ strongly if and only if $D=0$, by reflection. Ordinary mean-zero cancellation for $\lambda(n)$ controls the nonsummable weights. Proving that the arithmetic space has no surviving mass for the summable weights is the additional requirement.

For $(m,q)=1$ one can read the same effect from a prime dilation,
$$
 \Phi_Y(V_m)\ \longrightarrow\
   \chi(m)m^{-1/2}e^{-(\log m)|D|}e^{i(\log m)H}
   \quad\text{strongly}.
$$
On the layer at $a$ the residual cutoff factor is the ratio of the sums of $n^{-2a}$ through $Y/m$ and $Y$. It tends to $1$ for $a\ge1/2$ and to $m^{2a-1}$ for $a<1/2$. Thus saturation of the isometry bound at even one prime coprime to $q$ would suffice. The contraction itself follows for all layers.

## A prime-only upper bound on the displacement

For zeta fix $b>0$, let $\alpha=b+1/2$, $L=\xi'(1+b)/\xi(1+b)$, and set
$$
 N=(\alpha+D+iH)^{-1},\quad Q=(\alpha-D+iH)^{-1}.
$$
These Hilbert–Schmidt operators obey the exact identity
$$
 \epsilon_b:=\|N\|_2^2-\frac{L}{\alpha}
     =\tfrac12\|N-Q\|_2^2
     =2\|DNQ\|_2^2 .
$$
In fact $L=\sum_\rho(b+\beta)/|b+\rho|^2$ by the completed logarithmic derivative. Pair the terms at $d=\beta-1/2$ and $-d$ to get the middle expression. The last identity is the resolvent difference. Every summand on the right is nonnegative, and $\epsilon_b=0$ exactly when $D=0$.

The normal operator $N$ also gives the full regularized determinant
$$
 \det{}_2(I-zN)=e^{zL}\frac{\xi(1+b-z)}{\xi(1+b)} .
$$
Its nonzero eigenvalues are $(b+\rho)^{-1}$ with their orders, so the Hadamard product proof for the arithmetic compression applies. If $\epsilon_b=0$, the same determinant is then obtained from $(\alpha+iH)^{-1}$, the resolvent of the self-adjoint generator up to a scalar factor. This is how a proof of saturation would turn the joint construction into a spectral explanation of RH.

There is a variational formula on the original arithmetic Hardy quotient. Take $R_b$ from the [full determinant construction](dilation_quotient.md#the-full-euler-trace-and-determinant) and $C=R_b^*$. Then
$$
 \epsilon_b=\inf_S\|S C S^{-1}\|_2^2-L/\alpha ,
$$
where $S$ ranges over positive invertible finite-rank perturbations of the identity. For the lower bound, the sum of squared eigenvalue moduli never exceeds the squared Hilbert–Schmidt norm. For the reverse bound the generalized Hardy kernels at the zeros span a dense subspace. A function of $K$ orthogonal to all of them would be divisible by the full Blaschke product and so belong to $K^\perp$. Order the kernels in successive chains to obtain dense increasing finite-dimensional invariant subspaces. In an orthonormal basis respecting the resulting flag, the restriction of $C$ to its first $k$ vectors is upper triangular. Scale vector $j$ by $t^{k-j+1}$, $0<t<1$, and use the identity on the orthogonal complement. As $t\downarrow0$ the strictly upper triangle and the block from the complement into the finite span vanish. The reverse block was zero by invariance. The remaining complementary block tends to zero in Hilbert–Schmidt norm as $k\to\infty$.

Only the proof of the infimum used root vectors. In its evaluation one can restrict $S-I$ to finite spans of kernels at positive even integers, which are dense. Approximation of a fixed finite-rank perturbation in operator norm preserves positivity, invertibility and the Hilbert–Schmidt objective in the limit. All associated matrix entries and truncation errors are obtained from [real Euler products](dilation_quotient.md#euler-matrices-with-a-certified-truncation-bound).

At $b=15$ the identity metric gives $\epsilon_{15}<0.000471527$. Scaling the normalized kernel at $x=32$ by $2/3$ and keeping its orthogonal complement fixed gives **$\epsilon_{15}<0.000286117$**. To reproduce this bound, let $P$ be the kernel projection. Scaling by $u$ changes the squared norm by $(u^2-1)\|PC(I-P)\|_2^2+(u^{-2}-1)\|(I-P)CP\|_2^2$. The two block norms follow from the two rank-one defects of the compressed Blaschke multiplier $T=I-2bR_b$. In $I-TT^*$ the defect vector is $\sqrt{2b}K(\cdot,b)$. For $I-T^*T$ it is $\sqrt{2b}(\Theta(s)-\Theta(b))/(s-b)$, as one sees by projecting the discarded component of $((s-b)/(s+b))f$ onto the line $\Theta(s)/(s+b)$. The certificate uses no zero ordinates. [Euler calculation](certify_hardy_compression.py)

There is also a prescribed sequence of upper bounds. At dyadic $n=1,2,4,\ldots$ put $U_n=\operatorname{Tr}|C^n|^{2/n}$. Then $U_n\downarrow \|N\|_2^2$. Indeed Schatten Hölder gives $U_{2n}\le U_n$. For each $j$, the $n$th root of the $j$th singular value of $C^n$ tends to the $j$th eigenvalue modulus of $C$ in decreasing order. The exterior-power norm bounds its square by $(\prod_{i=1}^j s_i(C)^2)^{1/j}$. This is a summable majorant by Carleman's inequality, so one can take the limit of the traces. At each fixed $n\ge2$ replacing $C$ by the Euler compression $C_M$ changes $U_n$ by at most $n(\|C-C_M\|_2\|C\|_2^{n-1})^{2/n}$. Expand the difference of the powers, use ideal Hölder on each product and the Schatten $2/n$ power triangle inequality. The needed truncation error is given in the dilation construction. Proving $U_n\to L/\alpha$ would establish $D=0$. [Bhat and Bala, compact operator power limits](https://arxiv.org/abs/2408.16994)

**What finite-height verification controls.** If all zeros through height $T$ lie on the line, the exact defect gives a uniform upper bound for every $b>0$,
$$
 \epsilon_b\le\tfrac12\sum_{|\gamma|>T}\gamma^{-4}
 \le \frac{1+(1+1/T)^2}{2T^3}\frac{\xi'(1+T)}{\xi(1+T)} .
$$
The first inequality uses $|d|\le1/2$ in $2\|DNQ\|_2^2$. For the second, compare each $\gamma^{-4}$ with $(T+\beta)/[(T+\beta)^2+\gamma^2]$. The logarithmic derivative at $1+T$ is at most $1/T+1/(1+T)+\tfrac12\log((1+T)/(2\pi))$ by the Euler product and the bound $\Gamma'(x)/\Gamma(x)\le\log x$. The latter follows by applying Jensen's inequality to the logarithm of a gamma-distributed variable of mean $x$. The repository's untwisted calculation at $T=117$ yields $\epsilon_b<9.35\cdot10^{-7}$. Platt and Trudgian's independent verification at $T=3\cdot10^{12}$ gives $\epsilon_b<5.0\cdot10^{-37}$. Neither finite height determines whether the displacement vanishes above it. [Untwisted finite-band proof](real_axis_operator.md#the-finite-operator-through-height-117) · [Platt and Trudgian](https://arxiv.org/abs/2004.09765)
