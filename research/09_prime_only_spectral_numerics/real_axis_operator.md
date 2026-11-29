# A self-adjoint operator from real-axis integrals of the prime data

The ordinary Euler product determines a self-adjoint operator $H_{\rm line}$ whose spectrum consists of the critical-line zero ordinates, with their analytic multiplicities. Its definition uses positive integrals of a real function built from prime powers. It takes no zero ordinates or multiplicities as inputs. Completeness for **all** nontrivial zeros is equivalent to equality of two finite positive quantities at a single real Euler point.

## From prime powers to a real function

Fix $w>1/4$. Take the logarithmic derivatives $p_j(w)$ from the [absolutely convergent prime formula](prime_moment_operator.md#1-moments-evaluated-from-prime-powers), which includes the elementary and gamma factors of the completion. Compute real coefficients by
$$
 c_0=1,\qquad k c_k=-\sum_{j=1}^k p_j(w)c_{k-j}.
$$
Put $f(z)=\sum_{k\ge0}c_k z^k$ and $X(t)=f(w+t^2)$. To verify what these coefficients evaluate, write $F(v)=\xi(1/2+\sqrt v)$. The recurrence is logarithmic differentiation of $F(w-z)/F(w)$ at zero. The functional equation makes this ratio entire in $z$, so the series and each of its derivatives converge uniformly on compact sets. On the real axis $X(t)=\xi(1/2+it)/F(w)$ is real and even. In particular $X(0)\ne0$.

## A positive measure for each unit of multiplicity

For each integer $k\ge1$ let $G_k(t)=\sum_{j=0}^{k-1}X^{(j)}(t)^2$. For a compactly supported continuous test function $h$, define
$$
 \mu_k(h)=\lim_{\epsilon\downarrow0}\frac1\pi
     \int_{\mathbb R} h(t)\,
        \frac{\epsilon\,|G_k'(t)|}{G_k(t)^2+\epsilon^2}\,dt.       \tag{1}
$$
Every approximating measure is positive. With $k,\epsilon$ and the compact integration interval fixed, the integral can be approximated using finite Taylor polynomials and finite Euler sums. The denominator is bounded below by $\epsilon^2$ on that step.

For the proof, the zeros of $G_k$ on a compact interval are precisely the real zeros of $X$ of order at least $k$. They are isolated. Near each one, $G_k$ decreases to zero on the left and increases from zero on the right, as follows from its first nonzero Taylor term. On either side substitute $u=G_k(t)$. The kernel $\epsilon/[\pi(u^2+\epsilon^2)]$ has limiting mass $1/2$ on that half-interval. On compact sets away from the zeros the integral tends to zero. This proves existence in (1) and gives each such zero mass one in $\mu_k$.

Now form the Hilbert direct sum $\mathcal H=\bigoplus_{k\ge1}L^2(\mathbb R,\mu_k)$ and set
$$
 (H_{\rm line}u)_k(t)=t u_k(t),\qquad
 D(H_{\rm line})=\left\{u\in\mathcal H:
          \sum_k\int t^2|u_k(t)|^2\,d\mu_k(t)<\infty\right\}.
$$
Multiplication by $(t\pm i)^{-1}$ gives both resolvents. Thus $H_{\rm line}$ is self-adjoint on its stated domain. A zero of order $m$ supplies one independent direction in each of the first $m$ summands. Every bounded interval contains only finitely many directions, and the resolvent is compact. The sign of every approximating measure and the definition of the domain precede the identification of the eigenvalues.

Prime dilations recover the unitary group of this generator. In each of four Liouville parity channels a positive form made from additive shifts recovers its resolvent in trace norm. [Character twists, additive shifts and the grading](graded_prime_shifts.md)

## How to test completeness

Let $H_+$ be the restriction to $t>0$ and put
$$
 D(w)=p_1(w)-\operatorname{Tr}(w+H_+^2)^{-1}.
$$
The genus-zero product gives an exact accounting identity. Choose one zero $\rho=\beta+i\gamma$ with $\gamma>0$ from each reflection pair $\rho,1-\rho$, including analytic multiplicity. Then
$$
 D(w)=\sum_{\substack{\gamma>0\\\beta\ne1/2}}
        \Re\frac{1}{w-(\rho-1/2)^2}\ \ge\ 0.                     \tag{2}
$$
Indeed $p_1=F'(w)/F(w)$ sums the corresponding reciprocals for all positive ordinates. Terms for critical-line zeros equal precisely the trace on $H_+$. The remaining terms pair by complex conjugation and converge absolutely. Each real part in (2) is strictly positive because $w+\gamma^2-(\beta-1/2)^2>0$. Thus $D(w)=0$ at one Euler point if and only if $H_{\rm line}$ accounts for every zero.

Both sides of the required trace inequality can be obtained directly from prime data. In particular one can compute the entire trace with a single positive density. Let $h_T$ be continuous, compactly supported cutoffs increasing to one on $(0,\infty)$, with $0\le h_T\le1$. Then
$$
 \operatorname{Tr}(w+H_+^2)^{-1}
 =\lim_{T\to\infty}\lim_{\epsilon\downarrow0}\frac1\pi
   \int_0^\infty\frac{h_T(t)}{w+t^2}
       \frac{\epsilon X'(t)^2}{X(t)^2+\epsilon^2 X'(t)^2}\,dt.   \tag{3}
$$
At a common zero fill in the value $1/\epsilon$ for the last factor. At a zero $t_0$ of order $m$, the real analytic function $X/X'$ extends with derivative $1/m$. Substitution of $u=X/X'$ shows that the limiting local mass is $m$. Away from the zeros the last factor tends uniformly to zero on compact sets. This proves (3), taking the compact limit first. Equivalently one may add a positive constant to the denominator and let it decrease to zero with $T,\epsilon$ fixed, so numerical integration needs no common-zero decisions.

There is also an integer counting test. Varying $w$ rescales $X$ by a positive constant and leaves each limiting measure in (1) unchanged. For $u=(\rho-1/2)^2$ write $-u=a+ib$. All the nontrivial zero ordinates have $|\gamma|>1$ by the [first-zero count](first_zero_rouche.md), so $a>0$. Each function
$$
 w\Re(w-u)^{-1}=\frac{w(w+a)}{(w+a)^2+b^2}
$$
increases to one, since its derivative has numerator $a(w+a)^2+(2w+a)b^2>0$. Monotone convergence in (2) therefore gives
$$
 \lim_{w\to\infty} wD(w)
 =\#\{\rho:\Im\rho>0,\ \Re\rho\ne1/2\},
$$
with multiplicities and with infinity allowed. Any nonempty set on the right contains a pair $\rho,1-\overline\rho$. Consequently an upper bound strictly below two for $wD(w)$ along any unbounded sequence would also complete the construction.

For a quantitative bound, if every zero through height $T$ is certified on the line, (2) gives $D(w)\le\sum_{\gamma>T}\gamma^{-2}$ since $w>1/4$. For $T=3\cdot10^{12}$ this implies the unconditional estimate
$$
 0\le D(w)<1.48\cdot10^{-12}.                                    \tag{4}
$$
In fact write $N(t)=t\log(t/(2\pi e))/(2\pi)+R(t)$ for the number of positive zero ordinates through $t$, counted with multiplicity. The explicit zero-count estimate gives $|R(t)|\le\log t$ for $t\ge T$. Partial summation bounds the tail by
$$
 \frac{\log(T/(2\pi))+1}{2\pi T}+\frac{2\log T+1/2}{T^2}.
$$
The height computation enters only this numerical bound. [Platt and Trudgian, verified height](https://arxiv.org/abs/2004.09765) · [Hasanalizade, Shen and Wong, zero count](https://arxiv.org/abs/2107.06506)

Equality in (2) would identify $\det(I-z^2 H_+^{-2})$ with $\xi(1/2+iz)/\xi(1/2)$, by the genus-zero product. An independent proof still requires the lower bound $\operatorname{Tr}(w+H_+^2)^{-1}\ge p_1(w)$ from the ordinary prime data. The construction establishes self-adjointness and critical-line multiplicities without that bound. The [signed Möbius test](mobius_cutoff_test.md) gives a separate sufficient arithmetic estimate for equality.

## The finite operator through height 117

The [untwisted Euler interpolation certificate](untwisted_cone.md#extending-the-cone-to-slope-fifty-five) proves that the 37 positive ordinates through $T=117$ are simple and exhaustive. Thus the restriction of $H_{\rm line}$ to $[-T,T]$ is a 74-dimensional self-adjoint operator accounting for **every** zero in that band. Write $A_T$ for its 37-dimensional positive part. The following uniform estimate relates this finite operator to the full completed zeta function without a hypothesis on any higher zero.

Running `python3 certify_interpolated_cone.py --operator` in this directory produces the [finite operator record](critical_line_operator.json). Its dyadic midpoints give a signed diagonal matrix, with an individual radius for each eigenvalue. The largest radius is $2^{-43}$, which bounds the induced operator-norm error in the specified eigenbasis. The record also gives an additive edge for each Liouville parity channel.

At $w=961/4$, form the residual moments $r_j=p_j(w)-\operatorname{Tr}(w+A_T^2)^{-j}$. For $q=w+z^2$ and $|z|\le R$ with $Q=w+R^2<L=w+T^2-1/4$, one has
$$
 \frac{\xi(1/2+iz)}{\xi(1/2)}
 =\det(I-z^2A_T^{-2})
   \exp\!\left[-\sum_{j=1}^m\frac{q^j-w^j}{j}r_j+E_m(z)\right].
$$
The equality also holds at eigenvalues, with the error $E_m$ analytic throughout the disk. To bound it, the remaining zeros have nodes $x=1/(w-(\rho-1/2)^2)$ with $|x|\le1/L$ and $|x|/\Re x\le\sqrt{1+T^{-2}}$. The last inequality follows from $|\Im (1/x)|\le\gamma$ and $\Re (1/x)>\gamma^2$. Their total absolute mass is therefore at most $\sqrt{1+T^{-2}}\,p_1<0.019$, using the [first certified Euler moment](euler_moment_certificate.json). The genus-zero product for the remaining nodes gives a sum of $\log(1-qx)-\log(1-wx)$. Its absolutely convergent series yields
$$
 |E_m(z)|\le\frac{0.019}{m+1}
 \left[\frac{Q(Q/L)^m}{1-Q/L}+\frac{w(w/L)^m}{1-w/L}\right].
$$
With the twelve certified moments the omitted analytic term has modulus below $4.46\cdot10^{-15}$ on $|z|\le25$ and $1.68\cdot10^{-8}$ on $|z|\le50$. These bounds apply to the exact finite eigenvalues and moments. Interval evaluation of the finite expression must also propagate their numerical enclosures.
