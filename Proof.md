# Spiral sinks and a missing inner limit in the grid definition of probabilistic dimension

## Claim and scope

For [Physics Commons PC-707](https://openrsi.foundation/openrsi-physics/#commons/p/PC-707) the answer is **no**. In dimension two a nonempty open set of maps belongs to the closure of the exceptional set. In fact the examples used to prove density have singleton global attractors and two equal strictly negative Lyapunov exponents. Their Kaplan–Yorke dimension is zero. At the single fixed fraction $\theta=1/2$, a positive-measure set of initial points fails the required inner limit for arbitrarily small positive mesh sizes.

The order of quantifiers is essential. We use exactly the fixed half-open grid, real mesh sizes and eventual equality in the [registered V1 task](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/58f3f01a62c5abefba22238e72298ce5eda28832/tasks/PC-000707). The proof does not apply to a definition using a limsup instead, discarding a null set of mesh sizes, or counting mass under the limiting invariant measure. For our examples that measure is a point mass.

[Frederickson, Kaplan, E. Yorke and J. Yorke, JDE 49 (1983), pp. 189–190, Conjecture 2](https://doi.org/10.1016/0022-0396(83)90011-6) discuss convergence of finite trajectory counts just before their dimension formula. In the [scan](https://yorke.umd.edu/Yorke_papers_most_cited_and_post2000/1983_01_Frederickson_JDE_Lyapunov_Dim.pdf), the display on p. 190 retains $M$ in the numerator. We address the iterated ordinary limits made precise by Physics Commons. Results for the Hausdorff dimension of hyperbolic SRB measures, including [Wang, Cao and Zhao, ETDS (2024)](https://doi.org/10.1017/etds.2024.3), concern a different quantity.

## 1. A rotation lemma

Let $T$ add an irrational multiple $a$ of $2\pi$ to a circle of circumference $2\pi$. Here irrational means $a/(2\pi)\notin\mathbb Q$. Let $J$ add $\pi$. Assign $h=+1$ on the half-circle $[0,\pi)$ and $-1$ on the rest, so $h(Ju)=-h(u)$ including the two endpoints. Write

$$
S_m(u)=\sum_{j=0}^{m-1} h(T^j u).
$$

**Lemma.** For Lebesgue-almost every phase $u$, these integers are unbounded in both directions.

Indeed the set where they are bounded above is measurable and invariant under $T$ by the shift identity $S_m(Tu)=S_{m+1}(u)-h(u)$. Both $T$ and $T^2$ are ergodic. For example the Fourier coefficients of an invariant indicator vanish off zero because neither rotation has a nonconstant character with eigenvalue one. If the set has positive measure, it has full measure. Its translate by $J$ then gives a lower bound almost everywhere too. Thus $b(u)=\limsup_m S_m(u)$ is finite and integer valued almost everywhere. The equation $b(Tu)=b(u)-h(u)$ reverses its parity. The even set is invariant modulo null sets under $T^2$ and has measure half the total by the parity reversal. This contradicts ergodicity. Applying $J$ again proves the lower assertion.

## 2. An open family and a dense set of rotations

Use a closed disk $B$ of radius $1/4$ centered at $p_*=(2,1)$. Write coordinates with indices 0 and 1. Thus $0<p_1<p_0$ throughout $B$. For any two-by-two matrix $A$, set

$$
s=\tfrac12(A_{00}+A_{11}),\quad d=\tfrac12(A_{00}-A_{11}),\quad b=A_{01},\quad
u=\sqrt{-(d^2+bA_{10})}.
$$

Use zero for the square root of negative inputs in this continuous auxiliary function. Consider the family $\mathcal U$ of $C^2$ self-maps for which the following inequalities hold at every $x\in B$, using $A=Df(x)$.

* $f(x)\in\operatorname{int}B$ and $\|A\|<1/2$.
* $3/10<u<4/10$, $3/10<b<4/10$ and $|d|<1/10$.
* $\|D^2f(x)\|<1/1000$.

All conditions are open on jets by continuity and compactness. The affine map with fixed point $p_*$ and linear part $(v_0,v_1)\mapsto(v_1/3,-v_0/3)$ belongs to the family. Each member is a contraction on the complete disk and has a unique fixed point $p$ in its interior. Every orbit converges to $p$.

From now on take $A=Df(p)$. Its eigenvalues are $\lambda=s+iu$ and its conjugate. In particular $3/10<r=|\lambda|<1/2$. The maps for which $a=\arg\lambda$ satisfies $a/(2\pi)\notin\mathbb Q$ are dense in the family. Add $t(x-p)$ to $f(x)$ with $t$ real. The three jets vary continuously with $t$, the fixed point stays put, and $\lambda$ changes to $\lambda+t$. For a prescribed angle $\alpha$ the only possible parameter is $t=u\cot\alpha-s$. Avoiding the countably many rational turns is possible in every neighborhood of zero.

Fix such an irrational turn. Define a real linear isomorphism to the complex plane by

$$
Lv=(dv_0+bv_1)/u+i v_0.
$$

Since $u^2=-d^2-bA_{10}$, direct multiplication gives $LA=\lambda L$. Also $|Lv|\le 3|v|$ and $|v|\le 3|Lv|$. Indeed $|v_0|\le|Lv|$ and $b|v_1|\le u|Lv|+|d||v_0|$. The other direction follows from $|v_i|\le|v|$.

## 3. Normalized iterates and singular values

Write $x_j=f^j(x)$ and $w_j(x)=\lambda^{-j}L(x_j-p)$. The contraction bound gives $|x_j-y_j|\le2^{-j}|x-y|$, $|x_j-p|\le2^{-j}$, and $\|Df^j(x)\|\le2^{-j}$. The second derivative bound gives $\|Df(z)-A\|\le |z-p|/1000$. The segment joining $x_j$ and $y_j$ stays within distance $2^{-j}$ of $p$. Integrating along that segment gives

$$
|(x_{j+1}-y_{j+1})-A(x_j-y_j)|\le 4^{-j}|x-y|/1000.
$$

The chain rule gives the corresponding bound for $Df^{j+1}(x)v-A Df^j(x)v$ with $|v|$ in place of $|x-y|$. Applying $\lambda^{-j-1}L$ to these differences, either sequence $Z_j=w_j(x)-w_j(y)$ or $Z_j=Dw_j(x)v$ satisfies

$$
|Z_{j+1}-Z_j|\le \frac{3M}{1000r}(4r)^{-j}\le\frac{M}{64}(7/8)^j,
$$

where $M=|x-y|$ or $|v|$, respectively. Thus $|Z_j-Z_0|\le M/8$. Taking $y=p$ proves convergence to $w(x)$ with error at most $|x-p|(7/8)^j/8$. Passing to the limit for any pair gives

$$
|w(x)-w(y)|\ge |L(x-y)|-|x-y|/8\ge |x-y|/8 .
$$

This proves the required Lipschitz bound for the inverse on the image. For derivatives the same estimate relative to $Lv$ gives

$$
r^j |v|/16 \le |Df^j(x)v| \le 16 r^j |v|.
$$

Indeed $(1/3-1/8)|v|\le |Dw_j(x)v|\le(3+1/8)|v|$, and $L$ and its inverse have norm at most three. Apply the inequalities to singular vectors and take $j$th roots. Both limiting singular-value roots equal $r$ everywhere. This proves admissibility and $D_{\rm KY}=0$.

## 4. Transfer from angles to grid visits

Put $\rho=7/8$. For almost every $x\in B$, $w(x)\ne0$ and its phase $u$ satisfies the rotation lemma. In addition

$$
|\sin(u+ja)|>\rho^{j/2}\quad\text{eventually}.
$$

Indeed the bad angular lengths are at most $2\pi \rho^{j/2}$ by the chord bound for sine on $[0,\pi/2]$, and the sum is finite. Apply the first Borel–Cantelli lemma. Polar coordinates send angle-null sets to planar null sets in any bounded radial range. Pullback under $w$ preserves null sets here by the Lipschitz bound for the inverse. Also $(f(x))_0\ne p_0$ almost everywhere by the implicit function theorem since the derivative in direction 1 exceeds $3/10$. Lean only needs a positive-area set of such starting points, which follows immediately from continuity and the same nonzero derivative at $p$.

Fix any such $x$. From the choice of $L$,

$$
(f^j(x))_0-p_0
=r^j\left(|w(x)|\sin(u+ja)+O(\rho^j)\right).
$$

Since $\rho^j=o(\rho^{j/2})$, the sign agrees eventually with $h(T^j u)$. For visits numbered $1,\ldots,M$, replace $u$ by $Tu$ in the rotation lemma, which changes sums just by shifting and removing one term.

There are arbitrarily small meshes $e>0$ such that $p_0/e=k\in\mathbb N$ but $p_1/e$ is nonintegral. Indeed $p_1/p_0\in(0,1)$ so two consecutive integers $k$ cannot both give integral $kp_1/p_0$. Take such $e$ smaller than $|(f(x))_0-p_0|$. Write $l=\lfloor p_1/e\rfloor$. The first point visited is outside both cells $A=(k,l)$ and $D=(k-1,l)$. Eventually all visits belong to these two cells since the orbit converges to $p$. At those late times, membership in $A$ corresponds to positive sign and membership in $D$ to negative sign.

Let $A_M,D_M$ be the visit counts. For each fixed selected mesh,

$$
2A_M-M=S_M(Tu)+O_{x,e}(1),\qquad
2D_M-M=-S_M(Tu)+O_{x,e}(1).
$$

The errors are constant after the finite transient. Thus each cell covers at least half the visits infinitely often. But neither can keep that property forever. In fact if $2A_M\ge M$ then $A_M+D_M\le M-1$ because the first visit missed both, hence $2D_{M+1}\le 2D_M+2\le M<M+1$. A transition between the two majorities requires a time with neither. The same holds with the roles reversed. All other cells have bounded counts, so infinitely many large $M$ require at least two cells while infinitely many require only one.

The resulting failure of the inner limit holds for arbitrarily small meshes for almost every $x$ in a positive-area disk. In particular it negates `HasProbabilisticDimension` for **every** proposed value. Each map in our dense subset belongs to `exceptionalMaps B`. Its closure contains the nonempty open set $\mathcal U$. This contradicts `kaplanYorke_exceptional_nowhereDense`.

## 5. What the phenomenon measures

The count need only vary between one and two for this argument. Its logarithmic growth would still be zero under a limsup or liminf convention. The counterexample concerns the explicit requirement that the inner limit itself exist at every sufficiently small mesh. A separate checker for the negation, or a review of negative answers, is necessary to handle this direction. The current registered theorem asserts only the opposite implication about the closure.
