# Prime dilations, character twists and additive shifts on the spectral space

The [real-axis integral construction](real_axis_operator.md) gives an intrinsically self-adjoint multiplication operator $H$ from ordinary prime data. The construction below realizes its unitary evolution as a limit of arithmetic prime dilations. It also recovers $H$ from the additive shifts $n\mapsto n+h$ in each of four Liouville parity channels. Both limits use the same positive compressions. Their spectral identification extends to the critical-line zeros of each primitive Dirichlet character. Completeness for zeros off the line remains the trace question for zeta.

## The character and the spectral parameter

Fix a modulus $q$ and a character $\chi$ of its unit group, extended by zero on nonunits. For zeta take $q=1$. Let $H_\chi$ be the real-axis construction for the primitive completion inducing $\chi$. For a primitive nonprincipal character of conductor $q_*$, parity $e$ and root number $\omega$, the required real function is
$$
 X_\chi(t)=\omega^{-1/2}(q_*/\pi)^{(1/2+it+e)/2}
        \Gamma((1/2+it+e)/2)L(1/2+it,\chi_*).
$$
The functional equation makes it real for real $t$. Either root of $\omega$ gives the same measures. Use the entire $\xi$ completion for the principal character. The Taylor series of the entire completion at a real $s_0>1$ is determined by its absolutely convergent Euler product, its derivatives and its completion factors. The conductor and Gauss sum determine the latter for a primitive character. Removing the finitely many imprimitive Euler factors recovers the primitive function. Formula (1) of the real-axis construction now applies verbatim, including at any central zero. A complex character can have an asymmetric signed spectrum. Conjugating the character reflects the real-axis spectrum $t\mapsto -t$. [Dirichlet functional equation](https://dlmf.nist.gov/25.15#E5)

## One positive compression for the arithmetic operators

On $\ell^2(\{n:(n,q)=1\})$ use standard basis vectors $e_n$. Write $\lambda(n)=(-1)^{\Omega(n)}$, let $\Gamma e_n=\lambda(n)e_n$, and let $V_m e_n=e_{mn}$ for $(m,q)=1$. For $h\ge1$ let $S_h e_n=e_{n+h}$ if $(n+h,q)=1$ and zero otherwise. For a unit-group character $\eta$, $U_\eta e_n=\eta(n)e_n$ is unitary.

For each sign $a=\pm1$ set $L_{a,Y}=\sum_{n\le Y,\ (n,q)=1,\ \lambda(n)=a}1/n$. For large $Y$ both are positive. Define the isometry $W_{\chi,Y}(t):\mathbb C^2\to\ell^2$ by its two columns
$$
 v_a(n,t)=
 \frac{\mathbf1_{n\le Y,\ \lambda(n)=a}\,\overline{\chi(n)}n^{-1/2-it}}
      {\sqrt{L_{a,Y}}}.
$$
For a bounded arithmetic operator $B$, the two-by-two matrix $\Phi_{\chi,Y}^t(B)=W_{\chi,Y}(t)^* B W_{\chi,Y}(t)$ is a unital completely positive compression. Multiplication by this matrix field acts on the positive integral spaces defining $\mathcal H_\chi\otimes\mathbb C^2$. Write it as $\Phi_{\chi,Y}^{H_\chi}(B)$. This order of construction also allows the additive limit below to define the unbounded generator. The two parity copies mark the arithmetic channels. Either copy of $H_\chi$ has the original spectral multiplicities.

At every finite cutoff and for every $B$ the twist law is
$$
 \Phi_{\chi\eta,Y}^t(B)=\Phi_{\chi,Y}^t(U_\eta B U_\eta^*).
$$
In particular $U_\eta V_m U_\eta^*=\eta(m)V_m$ and $U_\eta S_hU_\eta^* e_n=\eta(n+h)\overline{\eta(n)}e_{n+h}$ on the surviving edges. This is covariance of the arithmetic input before evaluating the field at the chosen spectral generator. Each character uses its own spectral measure. Unitary conjugation of the completed generators for different characters would force them to have identical spectra.

Continuous prime phases give an exact spectral-parameter shift as well. With $U_\tau e_n=n^{i\tau}e_n$, one has $W_{\chi,Y}(t+\tau)=U_\tau^*W_{\chi,Y}(t)$, so translating $t$ agrees with conjugating the arithmetic input by $U_\tau$.

## Recovering the generator from multiplications and additions

Let $Z=\operatorname{diag}(1,-1)$, and let $J$ exchange the two basis vectors. Then $\Phi_{\chi,Y}^t(\Gamma)=Z$ exactly. For each $(m,q)=1$,
$$
 \lim_{Y\to\infty}\Phi_{\chi,Y}^{H_\chi}(V_m)
 =\frac{\chi(m)}{\sqrt m}\,e^{i(\log m)H_\chi}\otimes J^{\Omega(m)}
 \quad\text{in operator norm}.                                   \tag{1}
$$
Indeed only the entry with output parity $b=a\lambda(m)$ is nonzero in column $a$. Its scalar multiplier of $\chi(m)m^{-1/2+it}$ is $L_{a,Y/m}/\sqrt{L_{a,Y}L_{b,Y}}$. Both parity sums satisfy $L_{a,Y}\sim(\varphi(q)/(2q))\log Y$, by the mean-zero estimate for Liouville in fixed reduced progressions. This follows also from the two-point result below by taking means of finitely many translated sums and applying Cauchy–Schwarz. Two distinct primes coprime to $q$ have irrational log ratio. Thus their unitary evolutions in (1), after removal of the known scalar and parity flip, determine the strongly continuous group and its generator.

For genuine addition put
$$
 c_\chi(h)=\frac1{\varphi(q)}\sum_{r\bmod q}\chi(r+h)\overline{\chi(r)}.
$$
For fixed $q,h$,
$$
 \Phi_{\chi,Y}^{H_\chi}(S_h)\ \longrightarrow\
 c_\chi(h) I\otimes\frac12
     \begin{pmatrix}1&1\\1&1\end{pmatrix}
 \quad\text{strongly}.                                            \tag{2}
$$
For the $(b,a)$ entry, sum over $n,n+h\le Y$ with $\lambda(n)=a$, $\lambda(n+h)=b$. The summand before normalization is
$$
 \chi(n+h)\overline{\chi(n)}
 \frac{e^{it\ell_n}}{\sqrt{n(n+h)}},\qquad \ell_n=\log(1+h/n).
$$
On bounded $t$ intervals, replacing the last fraction by $1/n$ costs $O_{h,t}(1)$ after summation. On each surviving residue class the indicator of the two parities is $(1+a\lambda(n))(1+b\lambda(n+h))/4$. The logarithmic mean of the product of the two Liouville values is zero by Tao's theorem for the distinct affine forms $qj+r$ and $qj+r+h$. The single Liouville means vanish as well. For instance, average $K$ translates of $\lambda(qj+r)$, whose individual logarithmic means differ by $o(1)$ on translation. The mean square is $1/K+o_K(1)$ by the same theorem, then let $K\to\infty$. Each of the four parity choices therefore has logarithmic mass $(\log Y)/(4q)+o(\log Y)$ on that class. Summing the phases gives (2). Compact convergence and the contraction bound imply strong convergence on the full spectral space. If no edge survives the coprimality condition, $S_h=0$. [Tao, logarithmically averaged two-point correlations](https://arxiv.org/abs/1509.05422)

There is more information in a single additive edge than in its leading logarithmic average. Fix one surviving residue class and a parity channel $(a,b)$. There are arbitrarily large $n$ of that class and channel by the preceding calculation. For each such $n$ take $Y\ge n+h$ and insert the rank-one edge $|e_{n+h}\rangle\langle e_n|$ into the same compression. Its $(b,a)$ entry is precisely the displayed summand divided by $\sqrt{L_{a,Y}L_{b,Y}}$. Remove the known scalar, including the character phase, and take the imaginary part divided by $\ell_n$. The result on the physical spectral space is the bounded self-adjoint operator
$$
 B_{h,n}=\frac{\sin(\ell_n H_\chi)}{\ell_n}.
$$
These operators converge to $H_\chi$ on its domain and in strong resolvent sense along **each** surviving channel. In fact $|\sin(\ell_n t)|/\ell_n\le |t|$, and for every $T>0$
$$
 \big\|(B_{h,n}-H_\chi)\mathbf1_{[-T,T]}(H_\chi)\big\|
 \le T^3\ell_n^2/6.                                               \tag{3}
$$
Pointwise convergence of the resolvents and their uniform bound prove the strong resolvent assertion. Formula (3) gives a quantitative additive-shift reconstruction on a finite band. For zeta and $h=1$, the integers $1000001,1000002,1000004,1000007$ give respectively the parity channels $(+,-),(-,-),(-,+),(+,+)$. At each of these edges the error on the full certified band $|t|\le117$ is below $2.67\cdot10^{-7}$ for the exact spectral operator. The finite numerical matrix has its own enclosure error.

To recover the generator to the precision of the [dyadic matrix](critical_line_operator.json), take $n=2^{34}+j$. The offsets $j=1,2,3,5$ have channels $(+,+),(+,-),(-,+),(-,-)$ respectively, by trial division. Then (3) is at most $117^3/(6\cdot2^{68})<9.05\cdot10^{-16}$. The sine multiplier is 1-Lipschitz. Applying it to the dyadic matrix therefore recovers the exact band generator to within $2^{-43}+117^3/(6\cdot2^{68})<1.15\cdot10^{-13}$ in each channel.

The unit-modulus edge factors also compose exactly. Along $n\mapsto n+h\mapsto n+h+k$ the character phases multiply to $\chi(n+h+k)\overline{\chi(n)}$, and $\log((n+h)/n)+\log((n+h+k)/(n+h))=\log((n+h+k)/n)$. Dilation of both endpoints by $m$ preserves the edge time. These identities retain the arithmetic relation $V_m S_h=S_{mh}V_m$ on the coprime carrier.

## Recovering the ordinary resolvent trace in one parity channel

A single bounded sine approximation on an infinite-dimensional spectral space has a resolvent of its square with infinite trace. A positive sum over the arithmetic edges restores trace-norm convergence. Fix one surviving residue class modulo $q$ and the two parities. Let $E$ be the set of its edge starting points and $d=1/(4q)$ its logarithmic density. For $0<\epsilon\le1/4$ form the positive multiplier
$$
 k_\epsilon(t)=\frac{2\epsilon}{d h^2}\sum_{n\in E}
   n^{1-\epsilon}\big(1-\cos(t\ell_n)\big).
$$
The cosine is the real part of the normalized additive edge above. The nonnegative series defines a positive self-adjoint multiplication operator on its maximal domain. For each $w>0$,
$$
 \big\|(w+k_\epsilon(H_\chi))^{-1}-(w+H_\chi^2)^{-1}\big\|_1
     \longrightarrow 0\qquad(\epsilon\downarrow0).                \tag{4}
$$
Here $\|\cdot\|_1$ is the trace norm. In particular the ordinary trace in the [completeness test](real_axis_operator.md#how-to-test-completeness) is recovered using **any one** of the four parity channels for zeta, by restricting (4) to the positive spectral half.

To see the normalization, partial summation of the logarithmic density gives $\epsilon\sum_{n\in E}n^{-1-\epsilon}\to d$. For fixed $t$, $1-\cos(t\ell_n)=t^2 h^2/(2n^2)+O_{h,t}(n^{-3})$. Thus $k_\epsilon(t)\to t^2$, locally uniformly. A lower bound at large $|t|$ is needed to take ordinary traces.

Tao's theorem applies on windows $[x/\omega(x),x]$ for any $\omega(x)\to\infty$ with $\omega(x)\le x$. The same expansion in parities, residue substitution and fixed translations used in (2) give the mass $d\log\omega(x)+o(\log\omega(x))$ for $E$ there. Consequently there are constants $A>1,R_0$ for which every $[R,AR)$, $R\ge R_0$, has $\sum_{n\in E\cap[R,AR)}1/n\ge(d/2)\log A$. Otherwise one could select bad intervals with $A\to\infty$ and $R\to\infty$, contradicting the variable-window estimate on their endpoints. Summing the geometric blocks beyond $R$ yields
$$
 \sum_{n\in E,\,n\ge R} n^{-1-\epsilon}
 \ge \frac{d\log A}{2(A^\epsilon-1)}R^{-\epsilon}
 \gg_{E} R^{-\epsilon}/\epsilon .
$$
Take $R=\max(R_0,2h(1+|t|))$. For $n\ge R$, $|t|\ell_n\le1$ and $1-\cos(t\ell_n)\ge t^2h^2/(16n^2)$. This gives $k_\epsilon(t)\gg_{E,h}|t|^2(1+|t|)^{-\epsilon}$, uniformly in $\epsilon$. The summable majorant for the resolvent eigenvalues is a constant times $(1+|t|^{7/4})^{-1}$, by the $O_q(T\log(2+T))$ zero count. Pointwise convergence and dominated convergence over the eigenvalues, including multiplicities, prove (4). [Tao, variable logarithmic windows](https://arxiv.org/abs/1509.05422) · [Bennett, Martin, O’Bryant and Rechnitzer, Dirichlet zero counts](https://arxiv.org/abs/2005.02989)

## What the construction establishes

Multiplicative twists, the Liouville grading and literal additive shifts act before spectral completion. Their compressions recover the unitary group, and (4) recovers its resolvent trace. The compression of a product is generally different from the product of the compressed operators. For example (2) has rank one in the parity coordinate at $q=1$, while $S_h^*S_h=I$ on the arithmetic space. The identities survive removal of any finite set of real spectral atoms. Removing a positive atom lowers the positive resolvent trace. Consequently completeness still needs an estimate coupling the particular prime-defined measures to the first Euler moment. [The missing trace inequality](real_axis_operator.md#how-to-test-completeness)
