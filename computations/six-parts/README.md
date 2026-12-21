# The sharp count for six parts

**Sinity** · Independent transversals · Computer-assisted proof

Choose one representative from each of six groups. Each person is incompatible with at most half the size of one group, counting all their incompatibilities across the other five groups together. What is the smallest possible number of compatible committees?

**Theorem.** Let $d\ge1$ be an integer. In a graph of maximum degree at most $d$ with six specified parts of size $2d$, there are at least $2d^6$ independent transversals.

**Equality.** Arrange the parts in a circle. Split each part in half, designating one half for each neighbor. Between consecutive parts join their mutually designated halves completely. There are no other edges. These and only these configurations attain the minimum, up to relabeling.

Indeed a transversal in this example can be viewed as six arrows around the circle. Opposing arrows on an edge are forbidden. Thus all arrows must run clockwise or all must run counterclockwise, with $d$ choices in each part.

The result concerns the six-part case of [Buys, Kang and Ozeki, Conjecture 3.1](https://arxiv.org/html/2407.04367v1#S3.Thmthm1). See also [Cames van Batenburg, Haxell, Kang and Wdowinski, Conjecture 4](https://arxiv.org/abs/2611.21966). The proof builds on BeiningWu's four- and five-part random conflict graph arguments in [Left to Solve notes 2903030 and 2903033](https://lefttosolve.com/api/desk/board?problem=independent-transversals-count-at-twice-maximum-degree&since=0). An independent four-part argument with equality cases is described in [science-prince's research record](https://github.com/science-prince/ai-math-research-2026/pull/288). The general conjecture remains open.

The finite checks use Python 3.10 or newer and NumPy. Run the following from this directory.

    python3 verify.py

No data download, optimizer, or external table of graphs is needed. The proof below explains the reductions and the certificates. The calculation is independent of $d$. This is a computer-assisted proof with exact arithmetic. It has no Lean formalization at present.

## 1. A random graph on the six parts

Discard edges inside parts. Call parts *rows*, their vertices *labels*, and a pair of rows a *link*. Give each label mass $1/d$, so each row has mass two. Integrals use these masses and their products. Choose one label from each row independently and uniformly for the random experiment. Its expectations therefore divide by two for each row sampled.

Let $G$ be the conflict graph on the rows. Two rows are adjacent in $G$ when their selected labels are adjacent. Let $Z$ be the number of independent transversals divided by $d^6$, so $Z=64\Pr(G\text{ empty})$.

For each link $ij$, let $A_{ij}$ be the set of conflicting label pairs, of mass $q_{ij}$. Its probability in the random experiment is $q_{ij}/4$. For a label of row $i$ put $r_{ij}$ equal to the mass of its neighbors in row $j$. The following identities and inequalities will be used throughout.

$$
\int r_{ij}=q_{ij},\quad
\sum_{j\ne i}r_{ij}\le1,\quad
x_i=1-\sum_{j\ne i}r_{ij},\quad
d_i=\int x_i=2-\sum_{j\ne i}q_{ij}\ge0.
$$

Set $\sigma=\tfrac12\sum_i d_i=6-\sum_{i<j}q_{ij}$. Write $H(q)$ for the sum, over the fifteen perfect matchings on six rows, of the product of their three link weights.

In $G$ write $h,M,P$ for the counts of matchings with one, two, and three edges. Write $W,T,S,L,F$ for the numbers of wedges, triangles, three-edge stars, three-edge paths, and triangles with one pendant edge. Count edge subsets, without any condition on the other edges. A prime adds one distinguished disjoint edge to the indicated shape. The first finite inequality is

$$
\begin{aligned}
\mathbf1_{\{G\text{ empty}\}}\ \ge\ &
 1-h+M-P+W-W'-T+T'\\
 &-S+S'-L+L'+\tfrac56(F-F'). \tag{1}
\end{aligned}
$$

The verifier [motifs.py](motifs.py) assigns the indicated coefficients times six to edge subsets. It recognizes each listed shape by the degree sequences of its nontrivial components, which distinguish these particular shapes. Adding from a mask with one bit cleared to the mask with that bit set, successively for each of the fifteen bits, computes the sum of all subset coefficients. The verifier compares with the left side on all 32,768 graphs.

We take expectations in (1), multiply by 16 and subtract $1/2$. The target left side is now $(Z-2)/4$. The matching terms, including the subtraction, give

$$
\frac{2-H(q)}4 -\frac12\sum_{i<j} q_{ij}(1-q_{ij})
 +\frac32\sigma+\frac12\sigma^2-\frac12\sum_i d_i^2. \tag{2}
$$

For example the sum of paired products on disjoint links is
$\big((6-\sigma)^2-\sum_i(2-d_i)^2+\sum_{i<j}q_{ij}^2\big)/2$.
This gives (2) directly by independence on disjoint rows.

## 2. Keeping the labels at both ends of a link

The heavy links $q_{ij}>1$ form a matching. Fix them. Let $\mathcal P$ consist of symmetric zero-diagonal matrices with row sums at most two, entries in $[1,2]$ on these designated links and $[0,1]$ elsewhere. We will choose a probability law on its vertices $v$ with mean $q$. For now use an arbitrary such law, independent of all label choices.

In a mass integral over $A_{ij}$ fix the two endpoint labels and abbreviate

$$
r=r_{ij},\qquad s=r_{ji},\qquad
\alpha_k=r_{ik},\qquad\beta_k=r_{jk},\qquad x=x_i,\qquad y=x_j .
$$

Here and below $k,l$ range over the four remaining rows unless otherwise indicated. For one vertex $v$, put

$$
W_k=1-\frac14\sum_{ab\subseteq [6]\setminus\{i,j,k\}} v_{ab},
\qquad
L_{kl}=1-\frac14v_{ab}\quad(k\ne l),
$$

where $a,b$ in the second expression are the two unused rows. The sum in $W_k$ is over the three unordered links. For each triple $T=\{i,j,k\}$ choose weights, consistently for all three choices of link within $T$, with

$$
\sum_{a\in T}\lambda_{a,T}=2W_k,\qquad
0\le\lambda_{a,T}\le\frac56\min_{l\notin T}L_{kl}. \tag{3}
$$

For instance, equal weights work since $W_k\le L_{kl}$. Use $\lambda_i,\lambda_j$ as abbreviations for this triple inside sums over $k$.

We will allocate the star cost by polynomials $J_{i,j}$ of the row vector $u_i=(r_{ia})_{a\ne i}$. For each row they must satisfy the identity

$$
\sum_{j\ne i}r_{ij}J_{i,j}(u_i)=
\sum_{\{j,k,l\}\subseteq[6]\setminus\{i\}}
(1-v_{ab}/4)\,r_{ij}r_{ik}r_{il}, \tag{4}
$$

where $a,b$ are again unused. Individual polynomials may have either sign.

Define the following expression on a link.

$$
\begin{aligned}
B_v={}&-\tfrac12(1-v_{ij})+\sum_k W_k(\alpha_k+\beta_k)
       -\sum_{k\ne l} L_{kl}\alpha_k\beta_l\\
 &-\sum_k\Big[(\lambda_i+\lambda_j)\alpha_k\beta_k+
                     (\lambda_i x\beta_k+\lambda_j y\alpha_k)/2\Big]\\
 &-J_{i,j}(u_i)-J_{j,i}(u_j)+\tfrac12(x+y)\\
 &+\mathbf1_{\{v_{ij}\le1\}}\,(rs-v_{ij})(r+s+x+y)/4 .
 \tag{5}
\end{aligned}
$$

**Link estimate.** For every such law and every choice satisfying (3) and (4),

$$
Z\ge 4-H(q)+R(d)+4\sum_{i<j}\int_{A_{ij}}\mathbb E_v B_v,
\qquad
R(d)=\sum_{i<j}d_i d_j+\sum_i d_i-\tfrac12\sum_i d_i^2. \tag{6}
$$

To prove this, first regard every occurrence of $v$ in a disjoint-edge multiplier as averaged. The result is the actual multiplier, because those terms are affine in $v$. The first term of (5) accounts for the link sum in (2) as the integration domain has mass $q_{ij}$.

* A wedge centered at $i$ has scaled weight $2W_k$ in the mass integral on three labels. Give half to each incident link. This accounts for the $\alpha,\beta$ terms with coefficient $W_k$.
* A three-edge path has a unique middle link. Integrating the two outer labels gives exactly $L_{kl}\alpha_k\beta_l$ for ordered, distinct $k,l$. Stars give (4), since integrating $J_{i,j}$ over $A_{ij}$ supplies the factor $r_{ij}$ at row $i$.
* Combine a triangle with its possible pendant extensions. In the three-label mass integral restricted to mutual conflicts, the scaled cost after subtracting the paw gain is
$$
2W_k-\tfrac56\sum_{a\in T}\sum_{l\notin T} L_{kl}r_{al}.
$$
By (3) this is at most $\sum_{a\in T}\lambda_{a,T}(1-\sum_{l\notin T}r_{al})$. For row $i$ the parenthesis is $r_{ij}+r_{ik}+x$. Charge $r_{ik}+x/2$ on link $ij$ and $r_{ij}+x/2$ on link $ik$. On $ij$, the possible common neighbors in $k$ have mass at most $\beta_k$. This gives $\lambda_i(\alpha_k+x/2)\beta_k$. Adding the charge from $j$ yields exactly the subtracted diagonal and slack terms in (5).

For a light link the last term of (5) has nonpositive integral after averaging. In fact, enlarging the domain of a nonnegative integral to the product of the two rows gives

$$
\begin{aligned}
\int_A rs(r+s+x+y)
&\le \left(\int r(r+x)\right)\left(\int s\right)
    +\left(\int r\right)\left(\int s(s+y)\right)\\
&=q_{ij}\int_A(r+s+x+y).
\end{aligned} \tag{7}
$$

Here $A=A_{ij}$. On a designated heavy link the correction vanishes unless $v_{ij}=1$, when it is nonpositive pointwise. This argument is one reason for keeping the two label vectors together.

Finally the integrated $\tfrac12(x+y)$ term sums to $\tfrac12\sum_i\int x_i(1-x_i)$. Subtract it from the last three terms in (2). Since row mass is two, $\int x_i^2\ge d_i^2/2$, leaving at least $R(d)/4$. Multiplying by four gives (6).

## 3. A finite system of prices

For each vertex $v$ and unordered link $e$ we give a rational price $c_e(v)$ satisfying

$$
B_v\ge -c_e(v) \tag{8}
$$

for every pair of nonnegative endpoint vectors, each with coordinates summing to one when slack is included. Prices can be negative. For the law on vertices let $\bar c=\mathbb E_v c(v)$. Since the link domain has mass $q_e$, (6) and (8) reduce the theorem to choosing a law with

$$
H(q)+4\sum_e q_e\bar c_e-R(d)\le2. \tag{9}
$$

The rest of the proof consists of two independent finite inequalities, (8) and (9). They use the same prices. We explain the geometry first.

### Which vertices are needed?

Relabel so the designated links are the first $k$ of $01,23,45$, with $0\le k\le3$. Call a row saturated if its sum is two, and call a matrix saturated if all six rows are.

The fractional entries of a vertex, viewed as links, are disjoint odd cycles of half-integers. Indeed the unsigned incidence columns on fractional links, restricted to saturated rows, must be independent. A dependence gives a small perturbation of both signs preserving all tight constraints. In a connected fractional component with $a$ saturated and $b$ other rows there are at least $a+b/2$ links, since a saturated row cannot have exactly one fractional entry. Independence allows at most $a$. Thus $b=0$ and the component is a cycle. An even cycle admits an alternating perturbation. On an odd cycle, the two incident fractional parts must sum to one at each row, forcing one half throughout. Conversely fixing the integer entries and the cycle row equations determines these points uniquely.

The generator [vertices.py](vertices.py) chooses lower or upper integer values in each link interval and adds halves along disjoint odd cycles among rows whose current sum is one, avoiding links already at the upper endpoint. This gives 3,478, 1,006, 384 and 238 vertices in the four polytopes. Across them there are 43 types up to relabeling. Two saturated types have special roles.

* $C$ is a unit six-cycle.
* $D$ consists of two disjoint triangles with unit links.

These are all the saturated matrices with entries zero or one.

### Ordinary prices

Except on type $C$, allocate each star in (4) across its three links. Give the arm $ij$ the fraction $(1+2r-\alpha_k-\alpha_l)/3$. These three fractions add to one, so

$$
J_{i,j}=\sum_{k<l} L_{kl}\alpha_k\alpha_l
                         (1+2r-\alpha_k-\alpha_l)/3
$$

works, with the analogous formula at $j$. On an unsaturated vertex choose the three equal triangle weights $2W_k/3$. For a saturated vertex start from

$$
\lambda_{a,T}=\tfrac14\sum_{b\in T\setminus\{a\}}v_{ab}
                         +(4W_k-2)/3 .
$$

The triple and its complement have equal internal weight by the row equations, so these sum to $2W_k$. If the largest exceeds the cap in (3), move all three toward their common average by the same fraction until the largest equals the cap. This rule depends only on the triple and the matrix. The verifier checks (3) exactly.

It suffices here to take $x=y=0$. Transfer slack $x$ to $r$, with the four $\alpha$ entries unchanged. The score (5) cannot increase. The star price is nondecreasing with $r$. The last term gains at rate at most $s/2$, because $r+x$ stays fixed. The released triangle charge has rate at most $5(1-s)/12$, and the slack term loses $1/2$. The three rates together are nonpositive. Repeat at the other end.

The remaining polynomial has degree at most three in each endpoint separately. The verifier [charges.py](charges.py) takes its Bernstein coefficients on a product of two simplexes. For clarity, for any monomial $u^a$ of degree $m\le n$, replace it at a composition $g$ of $n$ by

$$
\frac{\prod_i (g_i)_{a_i}}{(n)_m},\qquad
(h)_j=h(h-1)\cdots(h-j+1).
$$

These numbers average back to $u^a$ when $g$ counts the results of $n$ independent draws with probabilities $u$, by counting ordered distinct draws. Use independent draws at the two endpoints. The minimum coefficient is therefore a lower bound for the polynomial.

Use $n=16$ for unsaturated matrices, $20$ on links of positive weight in $D$, $30$ on the remaining links in $D$, and $14$ otherwise. The diagonal entries of the matrix used in the check are $\lambda_i+\lambda_j$, the others are $L_{kl}$. Together these determine $W_k=\sum_{l\ne k}L_{kl}-2$. Permuting the four outside rows simultaneously on both sides preserves the check. When a permutation preserves the matrix, it suffices to enumerate one representative on the first side and all compositions on the second. There are 92 distinct checks.

For example, at counts $(r,x_1,\ldots,x_4)$, the contribution of one pair in the subtracted star price, multiplied by $432 n^2(n-1)(n-2)$, is
$$
-n(144 L_{kl}) x_k x_l(n+2r-x_k-x_l).
$$
The degree-two term supplies $n-2$ inside the last factor. The two falling squares each supply one more.

If $b$ is the minimum coefficient, set

$$
c_e(v)=\frac{1-\lfloor 12000 b\rfloor}{12000}.
$$

The extra unit deliberately makes (8) **strict** on every link of every type other than $C$. It will distinguish equality cases.

### Six-cycle prices

For $C$ take prices $0,7/100,0$ at cyclic distances one, two, three. For a triple with $h$ internal cycle edges use $\lambda_{a,T}=2/3$ if $h=0$, $1/2$ if $h=1$, and $\deg_T(a)/4$ if $h=2$. For the last case the degrees are $1,2,1$. The cap in (3) holds in all three cases.

This is the one type where we use signed star prices. Number rows modulo six in cycle order. Put $u(a)=r_{i,i+a}$ for $1\le a\le5$. The 39 integer values in [cycle.py](cycle.py) specify a table $z_{d;ab}$ with symmetry under exchange of $a,b$ and simultaneous reflection of the three displacements. For $D_0=696192$, put

$$
J_{i,j}(u)=D_0^{-1}\sum_{a,b=1}^5 z_{j-i;ab} u(a)u(b)
$$

with ordered $a,b$. For every multiset of three displacements $d,a,b$ the verifier checks that $z_{d;ab}+z_{a;db}+z_{b;da}$ equals $(D_0/2)(1-v_{ef}/4)$ if they are distinct and zero otherwise. Here $e,f$ are the two unused nonzero displacements. For distinct indices each summand occurs twice in the cubic expansion. For repeated indices the stated zero identity also cancels the coefficient. This proves (4).

We verify (5) with both slacks present. It is at most quadratic in each endpoint separately. Polarize using two vectors in each endpoint, averaging arguments for a linear term and using the symmetric bilinear form for a quadratic term. The average on independent arguments with the given means gives back the polynomial.

For an ordinary probability vector $u$ of length five take the successive differences of
$\lfloor 4\sum_{a\le k} u(a)+\xi\rfloor$, $k=0,\ldots,5$, with $\xi$ uniform on $[0,1)$. The resulting integer vector sums to four and has mean $4u$. For any two realizations, their prefix sums differ either always by zero or one, or always by zero or minus one, by ordering the two shifts. This leaves 495 unordered pairs of vectors, including repetitions. Use these vectors divided by four as the polar arguments. With slack, mix this construction on the normalized ordinary part with the pure slack vector. Two slack draws add one pair. For a mixed pair, linearity reduces the ordinary draw to one of the five pure coordinates. Thus 501 pairs suffice per endpoint.

The verifier multiplies by $512D_0$. In actual row coordinates with one slack coordinate, write $a,b$ and $c,d$ for the integer pairs, $X=a+b,\ Y=c+d$. For the left chord write $p(a,b)$ for its contraction against $z$ in displacement coordinates, and $r_2=2a_j b_j+a_j b_{\rm slack}+a_{\rm slack} b_j$. Use $s_2$ similarly on the right. With $K$ the matrix of the remaining bilinear terms times $D_0$, the integer score is

$$
8X^{\mathsf T} K Y+(D_0/2)(r_2 Y_i+s_2 X_j)-32(p(a,b)+p(c,d)).
$$

Here the remaining terms omit the two star prices and $rs(r+s+x+y)/4$. Linear and constant terms become bilinear using the coordinate sums. In particular $K$ includes the slack terms and $-v_{ij}(r+s+x+y)/4$. The minima after rescaling are $0,-501/7252,0$ for the three distances. Rotation and reflection cover all links. This proves (8), with strictness at distance two.

## 4. Choosing a law with the right mean

A point of a polytope can have many expressions as a mixture of vertices. The expected prices can vary among them. We only need one expression for which (9) holds.

Let $\mathcal B$ be the symmetric polarization of the left side of (9) as a cubic in the law. For a product of $m$ expectations, assign its factors to $m$ distinct slots among three and average over these assignments, ignoring unused slots. Extend from three point masses by trilinearity. On three copies of a probability law this gives exactly the left side of (9).

Here is the integer calculation used in both global checks. Write $D_1=12000$ and store for a vertex $v$ the vectors $P_v=2v$ on unordered links, $A_v=D_1 c(v)$, $Z_v=2d(v)$ on rows, and $s_v=\sum_i(Z_v)_i$. To evaluate $6D_1\mathcal B$ on three vertices, take the following sum.

* For each perfect matching take all six assignments of its three links to slots. Multiply the corresponding three $P$ entries by $D_1/8$.
* For each unordered pair of slots $a,b$ add
$$
2(A_a\cdot P_b+P_a\cdot A_b)
-\frac{D_1}4\big(s_a s_b+2s_a+2s_b-2Z_a\cdot Z_b\big).
$$

The formula follows by expanding $R(d)=\frac12(\sum d_i)^2+\sum d_i-\sum d_i^2$. In particular the test threshold is $12D_1$.

### The saturated face

On the face with all row sums two we require a small additional property of the support of our law. If a double triangle $D$ occurs, the other saturated vertices in the support must be neighbors of $D$ in the edge graph of the saturated polytope. The program [saturated.py](saturated.py) verifies this case as follows.

Two distinct vertices are neighbors precisely when the face given by their common tight bounds has just two vertices. The verifier finds each set $N(D)$ of neighbors this way, and checks that no two double triangles are neighbors.

Call the convex hull of the vertices other than double triangles the core.

**Zero or one designated link.** For each $D$, the functional $P_D\cdot P_v$ exceeds 16 at $D$, is exactly 16 at its neighbors and is below 16 elsewhere. This is checked on every vertex. Cutting off $D$ at 16 creates no new vertices, since the edges from $D$ end on the section. The cut leaves neighborhoods of the other double triangles unchanged as they are strictly below the plane. Successive cuts therefore produce exactly the core. The part removed at $D$ is a cone over the face with vertices $N(D)$.

**Two designated links.** We give the details because the neighboring vertices need no longer lie in a common plane. In an original face $F$ put $Q_F=\operatorname{conv}\{v\in F : v\text{ is not a double triangle}\}$. Use it whenever nonempty. A linear functional positive on some vertices of $F$ and nonpositive at all its ordinary vertices is positive at just one double triangle $D$. Indeed every vertex outside the maximum face admits a strictly increasing incident edge, and the edge graph of the maximum face is connected. These elementary polytope facts also follow from generation of the feasible cone by edge directions and ordering vertices by a generic functional. The positive vertices are therefore connected, while double triangles are pairwise nonadjacent.

A point outside the core in the saturated polytope is strictly separated from it by an affine functional, normalized to have maximum zero on the core. Intersecting with the nonnegative halfspace gives only $D$, original zero vertices and cuts on edges from $D$. Each original zero vertex admits an increasing edge to $D$. Thus the point is a mixture of $D$ and members of $N(D)$.

Within $Q_F$ we also need to describe its relative boundary. A boundary point in a proper original face $J$ of $F$ belongs to $Q_J$ because all its representing vertices share the tight defining bounds. Otherwise the point lies in the relative interior of $F$. Choose a supporting affine functional nonconstant on $Q_F$, with maximum zero there and value zero at that point. It has positive maximum on $F$, since the point is interior in $F$. As above, every ordinary vertex on the supporting plane is a neighbor of the unique positive $D$ in $F$. Hence the boundary point can be represented using just $F\cap N(D)$. This works even when $Q_F$ has lower dimension than $F$.

**Three designated links.** There is no double triangle, as a matching inside two disjoint triples has size at most two.

**Chains of faces.** In the first case use faces of the core, with the additional cuts above. In the second use original faces $F$ and the sets $Q_F$. In the third use original faces. In each case let $\mu_F$ be uniform on the ordinary vertices of the current face, omitting double triangles. Its mean is relatively interior to their convex hull. Continue the ray from this mean through the target point to the relative boundary, expressing the target as a mixture of the mean and the boundary point. Stop if the target equals the mean. Otherwise recurse on a proper face. In the two-link case we may instead terminate with a law on $F\cap N(D)$, as proved above.

The resulting law is a mixture of uniform laws along a nested chain, possibly with this last additional law. The verifier tests

$$
\mathcal B(\mu_F,\mu_J,\delta_w)\le2
$$

for nested faces $F\supseteq J$ and every ordinary vertex $w$ of $J$, allowing equal faces. It sums the first slot of the tensor over all ordinary vertices of $F$. For each $J$ it tests column sums on the ordinary vertices of $J$ with the appropriate scale. If all entries already pass the single-entry bound, this covers all descendants. This proves the comparison for triples of the chain laws by linearity in the last slot. In the two-link case the verifier also tests a first slot $\mu_F$ against any two members of $F\cap N(D)$, and all triples from $N(D)$. These are exactly the extra comparisons needed for the possible final law.

Finally it checks $\mathcal B(\delta_D,\delta_a,\delta_b)\le2$ for $a,b\in\{D\}\cup N(D)$. For the first case, represent the base point by the chain construction on the base face. For the second, any law on the neighbors is permitted. Expansion by trilinearity now proves (9) on the saturated face, with the required support property. If the target is in a smaller original face, every representing vertex necessarily lies in that face.

### Allowing unsaturated rows

The final calculation [faces.py](faces.py) starts at the whole polytope. On any visited face containing unsaturated vertices it finds a nonempty subset of them whose uniform law $\alpha$ has

$$
\mathcal B(\alpha,\nu,\nu)\le2 \tag{10}
$$

for every probability law $\nu$ on that face satisfying the support property for its saturated vertices.

For a candidate set of size $m$ sum the integer matrices $6D_1\mathcal B$ over its first-slot vertices. Entries on forbidden pairs in the last two slots can be set to zero, since such a pair cannot occur in the support of $\nu$. The program checks that the resulting symmetric matrix $R$ has entries at most $b=12D_1 m$. An alternative sufficient test is
$R_{ii}+\sum_j(R_{ij}-b)_+\le b$ for every $i$. Indeed each off-diagonal excess can be paid by diagonal savings using $2\nu_i\nu_j\le\nu_i^2+\nu_j^2$. The search starts with the vertices of largest total deficit and can remove candidates suggested by a violating pair. Only the final exact test certifies the chosen set.

Continue from the mean of $\alpha$ through the target to a facet that omits some vertex of the set. Such a facet exists for a distinct target, by boundedness and a defining inequality initially slack becoming tight. Recurse there to obtain a law $\beta$ satisfying (9). If the target equals the mean, simply use (10). Otherwise let the required mixture be $t\alpha+(1-t)\beta$. Adding unsaturated vertices preserves the support condition. For $\gamma_u=(1-t)\beta+u\alpha$, $0\le u\le t$, trilinearity and (10) imply

$$
\frac{d}{du}\mathcal B(\gamma_u,\gamma_u,\gamma_u)
=3\mathcal B(\alpha,\gamma_u,\gamma_u)
\le 6(1-t+u)^2.
$$

Here we normalize $\gamma_u$ when it has positive mass. Integrating and using (9) for $\beta$ proves (9) for the mixture. The recursion stops on saturated faces or at a verified mean. Combining (6), (8) and (9) proves $Z\ge2$.

## 5. Why equality forces the circle

Suppose $Z=2$. Some link is occupied since otherwise $Z=64$. Take the law provided by Section 4. The deliberate strictness in (8) on every link of every vertex other than $C$ forces the law to be supported on six-cycles. Hence all row sums of $q$ are two, every label has total degree $d$, and all link weights are at most one. Strictness at distance two forces those links to be empty for each cycle in the support. Fixing any such cycle, we see that the occupied links run between its two parity classes. In particular each row meets at most three others.

All links are light, and (7) must be equality on each. Its nonnegative integrand on the full product is strictly positive wherever both endpoint degrees on the link are positive. Thus every occupied link is a complete bipartite graph on its two nonisolated supports. Each of these supports has mass at most one, since it is the neighborhood of any label in the opposite support.

Consider a row of mass two. Its labels are covered by at most three supports of mass at most one each. Some label belongs to only one support, since covering every label twice would need mass at least four. That support gives all its labels degree $d$ on the link, so is disjoint from the others. Its complement in the row has mass at least one and is covered by at most two supports. If a label there belongs to just one, that whole support too is disjoint from the other, by the same degree argument. In that case every link from the row has opposite support of mass one, so all labels of this row use a single link. Otherwise the two remaining supports coincide with the complement, and all three supports in this row have mass one.

It remains to exclude fractional splits. Consider a link with $0<q_{ij}<1$. Some support has mass less than one, so that endpoint is in the first case. Its opposite endpoint gets less than full degree from the link and is in the second case. Orient this link with the first endpoint at $i$. Its positive labels have $r=1$ and the other end has $s=q_{ij}$. Every opposite label on this link has just one further occupied direction $k$ of degree $1-q_{ij}$. The two coincident supports at $j$ have mass one, so $q_{jk}=1-q_{ij}$. Also $q_{ik}=0$ by the parity classes. Thus the mean $W_k$ is $3/4$, since the triple and its complement have the same total link weight.

Now sum the mean scores (5) over all links with their actual mass measures. All stars vanish in the sum by (4), as no label has more than two occupied directions. On a unit link both ends are pure. On a fractional link one end is pure, so the terms involving both $\alpha$ and $\beta$ vanish, and $rs=q_{ij}$ makes the mean correction zero. The remaining contribution to the sum is exactly

$$
\sum_{i<j}\frac14 q_{ij}(1-q_{ij}).
$$

Every price integrated against a positive link is zero in the equality case, since the law uses only cycles and links at distance two in any such cycle are empty. A positive sum of scores would therefore make (6) strict relative to the target. All links must have weight zero or one.

The occupied links form a bipartite simple two-regular graph on six rows. It must be a single six-cycle. The two links in each row use disjoint supports of mass one each and join their respective halves completely. Every label already has degree $d$, so there were no discarded edges within rows. This proves the equality assertion.

## Reproduction notes

The checker constructs the pointwise inequality, vertex sets, link prices and global comparisons afresh. The only supplied coefficient table is the signed six-cycle allocation. Its conservation and performance are both checked.

| Designated heavy links | Vertices | Saturated vertices | Saturated face sets checked, including images | Unsaturated face representatives |
|---:|---:|---:|---:|---:|
| 0 | 3,478 | 130 | 60,123 | 3,655 |
| 1 | 1,006 | 43 | 13,389 | 12,898 |
| 2 | 384 | 24 | 4,715 | 12,498 |
| 3 | 238 | 25 | 5,733 | 3,361 |

In a polytope described by linear inequalities every facet of a face arises as a maximal nonempty proper intersection with a defining equality. This is how both recursions obtain their children. The saturated calculation caches sets of vertices under permutations preserving the designated links. The full calculation records which of the thirty box bounds and six row bounds are tight on the entire face, minimizing that mask under the same group. A face is determined by these tight bounds, so equivalent keys represent equivalent problems.

The array arithmetic uses signed 64-bit integers. In the ordinary local tests the common denominator is $432 n^2(n-1)(n-2)$, at most $316\,000\,000$. Matrix entries before scaling are in $[0,2]$, the stored link weight is at most four, and the counts are at most thirty. Even taking absolute values before summing, the local scores and their intermediate products are below $10^{12}$. In the global tests $|A_e|\le12000$, $P_e,Z_i\le4$, and $s\le24$. Substitution into the displayed polarization bounds the absolute sum of terms per triple by $10^8$. At most $3478^2$ such contributions are summed in any one entry or test. The cycle calculation and the face bit sets use Python integers. No floating-point comparison is used to certify an inequality.

**Authorship and verification.** Sinity directed the research. OpenAI Codex agents developed the argument and software, with independent agent checks of the reductions and computations. Anthropic Claude Fable agents contributed exploratory work on the broader counting problem. This account makes no claim of independent human refereeing.
