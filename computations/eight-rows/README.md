# Four choices per group, through eight groups

**Sinity** · Independent transversals · Computer-assisted proof

**Theorem.** Partition a graph of maximum degree at most two into $n$ rows of four vertices each, where $1\le n\le8$. At least $2^{n+1}$ choices of one vertex in every row contain no edge. For $3\le n\le8$ equality is attained only by the ring described below.

This is the degree-two case of [Buys, Kang and Ozeki, Conjecture 3.1](https://arxiv.org/html/2407.04367v1#S3.Thmthm1) through eight rows. It is independent of the [proof for four to seven rows at every degree](../few-rows/README.md). It uses the idea of our [earlier proof for six rows](https://github.com/Sinity/independent-transversals/blob/8551fbe/computations/six-parts/README.md), counting small subgraphs on a trial selection. Earlier versions of that idea for four and five rows appear in [BeiningWu’s notes 2903030 and 2903033](https://lefttosolve.com/api/desk/board?problem=independent-transversals-count-at-twice-maximum-degree&since=0). See also [Cames van Batenburg, Haxell, Kang and Wdowinski, Conjecture 4](https://arxiv.org/abs/2611.21966).

The two finite checks use only Python 3 and a C++20 compiler. To run them together use `python3 run.py`. The proof uses exact signed integer arithmetic. It has no Lean formalization.

## 1. Reductions and equality

Call the four vertices in any row its labels. Discard edges within rows. In a ring of at least three rows, split each row into two equal halves, one assigned to either neighbor around the ring. Link the designated halves on every consecutive pair by all four edges. Each chosen label points to its assigned neighbor, and opposing arrows are forbidden. Hence all arrows run clockwise or all run counterclockwise. This gives exactly $2^{n+1}$ legal choices, with uniform label marginals under the uniform law on those choices.

Use induction, retaining the uniform-marginal conclusion at equality. One row is immediate. For two rows there are at most eight edges, so at least eight legal choices. At equality the bipartite graph is regular of degree two and all marginals are uniform.

Make the graph maximal by adding edges between distinct rows subject to the degree cap. It suffices to prove the theorem then. Indeed removing even one edge of a ring permits a new legal choice. Choose both its endpoints and direct all remaining rows along the path toward one of those endpoints, introducing no other opposing pair.

If a row has at most four incident edges, remove it. Assign the outside endpoints of its edges, with repetitions, to two bins of size at most two, avoiding any repetition in a bin. This is possible by listing identical endpoints together and alternating bins. Add an edge inside each two-element bin meeting two different rows, ignoring duplicates. Every label gains at most the degree it lost. In a legal selection of the reduced graph, at most one endpoint per bin is present, so at least two choices in the removed row are free. This proves the count by induction. Equality would force equality in the smaller graph. Under its uniform legal law the expected number of selected endpoints counted with multiplicity is at most $4/4=1$. Thus some choice has at least three lifts, a contradiction.

If two rows contain a complete two-by-two link, its four labels have no further edges. Contract the two rows by keeping their two complementary halves $U,V$ as a single row, discarding any edges within the new row. Each legal choice in the contracted graph lifts in two ways by using the deleted half of the opposite row. Thus the count follows, and equality forces equality after contraction. In that case every label in the merged row has degree two externally. No edges were discarded between $U$ and $V$.

When three rows were present originally, the contracted graph is a regular pair of rows. If $u\in U$ and $v\in V$ leave even one label free in the third row, there is an additional lift. Otherwise every such pair has complementary neighborhoods in the third row, so each half has a single neighborhood and the original graph is the ring. With more than three rows, the contracted graph is a ring by induction. If one of its two ports in the merged row meets both $U$ and $V$, choose a label in each intersection. They have identical outside neighborhoods, so any legal completion for one works for both, an additional lift. Thus the ports coincide with $U,V$ up to interchange. Undoing the contraction inserts one row into the ring.

It remains to show strict inequality when there is no complete two-by-two link, the graph is maximal and every row has at least five incident edges. Vertices of degree less than two in distinct rows must be adjacent. If they occur in several rows there can therefore be only two, with degree one each. Otherwise all deficits lie in one row and their sum is even and at most three. Consequently the row sums of the edge multiplicities are all eight except for deficits of types $(0,0)$, $(1,1)$ or $(2,0)$.

## 2. The graph on a selection

For every selection of one label per row let $H$ have an edge between two rows if the two labels conflict. Its maximum degree is two. Write $p(H)$ for the alternating sum over all matchings in $H$, giving each matching of size $k$ weight $(-1)^k$, including the empty matching. For a triple $T$ put $b(T)=(|E(H[T])|-1)_+$. This counts wedges minus triangles on the triple.

Let $P_j$ range over copies of a path on $j$ vertices, unoriented and not necessarily induced. A path in a cycle can therefore have adjacent endpoints. Let $c_j$ count cycles of length $j$. The following pointwise inequality holds on at most eight vertices.

$$
\begin{aligned}
\mathbf1_{E(H)=\varnothing}\ \ge\ &p(H)+\sum_T b(T)p(H-T)-\sum_{P_4}p(H-P_4)\\
&-\sum_{P_5}\sum_{T\cap P_5=\varnothing}b(T)
-c_7-\binom{c_4}{2}.
\end{aligned}
$$

[The first check](motifs.py) evaluates this directly on all 119 nonempty vertex-set types of orders one through eight. Every component is a path, including an isolated vertex, or a cycle of length at least three. Generate multisets of these components in lexicographic order. Count matching weights by either omitting the first vertex or matching it to each of its neighbors. For paths keep only the orientation with the smaller initial endpoint. This test is independent of the labels and the graph between rows.

## 3. Summing over selections

Let $m_{ij}$ be the number of edges on the link between rows $i,j$. For $S$ a set of rows let $M(S)$ be the sum of $p(H[S])$ over selections just in $S$. For any $i\in S$, with $A=S\setminus\{i\}$,

$$
M(\varnothing)=1,\qquad
M(S)=4M(A)-\sum_{j\in A}m_{ij}M(A\setminus\{j\}).
$$

The recurrence uses disjointness of the matched rows. A fixed wedge on a triple contributes $M(\overline T)$, reduced by one such term per triangle. A fixed four-label path on four distinct rows contributes $-M(\overline{P_4})$. Bars denote complementary row sets.

We bound all three remaining deductions by an extra cost per four-label path. Use $c=0$ through six rows, $c=1$ at seven, and $c=13$ at eight. Each five-label path has exactly two four-label subpaths, so charge half the cost to each. A fixed four-label path extends in at most two ways, one at each end. Once extended in eight rows, the remaining triple has at most twelve wedges summed over its label selections, since there are just twelve possible center labels and each has degree at most two. This costs at most twelve per path. Each seven-cycle contributes one per choice of the remaining labels, at most four in total, spread among seven paths. For a pair of four-cycles use one eighth at each of the eight paths. A fixed four-label path in a four-cycle has at most four possible partner cycles among the sixteen remaining labels, since distinct cycles are disjoint. The cycle costs do not coexist on a fixed path. This proves the stated allowance.

## 4. Charging the middle edge

Multiply the lower bound by six. An endpoint of a label edge on link $ij$ is called split if it has another neighbor in a row other than $i,j$. Allocate half of each wedge to each of its two edges, and one third of each triangle deduction to each edge. Allocate a four-label path and its allowance to its middle edge.

For a fixed link set $C_k=M(\overline{\{i,j,k\}})$. For each label edge the local contribution is as follows.

* Neither endpoint split gives zero.
* One endpoint split to row $k$ gives $3C_k$.
* Both split to $k$ give $6C_k$, or $4C_k$ if the three labels form a triangle.
* Endpoints split to distinct rows $k,l$ give $3C_k+3C_l-6(M(\overline{\{i,j,k,l\}})+c)$.

For the one-endpoint lower bound $s$ minimize over all $k$ with $m_{ik}+m_{jk}>0$. For the two-endpoint lower bound $t$ minimize over $k,l$ with $m_{ik}m_{jl}>0$, allowing $k=l$. Initialize these minima to $Q=3\cdot4^{n-3}$ and $2Q$ respectively, and further lower $t$ to at most $s+Q$. All such caps only weaken the bounds.

Enumerate the $2^{16}$ possible bipartite links, omitting degrees greater than two and complete two-by-two subgraphs. For each size $e$ retain the possible pairs $(u,v)$ counting edges with exactly one or two endpoints of **link degree one**. At full degree two these endpoints are precisely the split endpoints. The nominal payment for the link is the least $us+vt$ among the profiles of size $m_{ij}$. If an endpoint of link degree one is missing its other edge globally, dropping its split status reduces this payment by at most $\max(0,s,t-s)$. Drop two statuses successively if needed. Charge each row deficit at the largest of these rates among its incident links.

## 5. The finite matrix check

[The second check](matrices.cpp) starts from $6(M([n])-2^{n+1})$, adds the link payments and deducts the deficit charges. The result is strictly positive in all 27,332,973 matrix checks. At order eight the minimum scaled margins in the three deficit classes are 700, 3,200 and 1,802, respectively. It generates symmetric nonnegative integer matrices with zero diagonal and the specified row sums, filling the upper triangle in row order and decreasing both remainders at each step. Place deficient rows first. In the regular case put a largest entry in positions $0,1$. When two consecutive remaining columns have the same deficit and identical earlier entries, their order is free, so we may sort their current entries decreasingly. These choices retain a representative of every possible matrix. Keeping duplicate representatives is harmless.

The matching sums have absolute values bounded recursively by $F_0=1$, $F_1=4$, $F_j=4F_{j-1}+8F_{j-2}$. All values, including the scaled totals on at most 32 label edges, fit signed 32-bit integers. The verifier prints the number of matrices and the least scaled margin for each order and deficit type, and exits on any nonpositive margin.

The reductions now prove both the bound and equality characterization by induction. This is a partial result on the general conjecture. The degree-two argument uses the path and cycle decomposition of the sampled graph throughout.

**Authorship.** Sinity directed the work. OpenAI Codex (GPT-6.3 Astra) developed this argument and its checkers. The wider project also used Anthropic Claude Fable 5.2. No human mathematical review is claimed.
