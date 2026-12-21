# Independent transversals at maximum degree two

**Sinity** · December 2026 · Computer-assisted proof

Split a finite simple graph into $n$ rows. A transversal chooses one vertex, called a label, in each row. It is independent if no two of its labels are adjacent. Write $N$ for the number of independent transversals. We can discard edges within rows throughout.

**Theorem.** Suppose $n\ge1$, each row has four labels and each label has at most two neighbors. Then
$$
                         N\ \ge\ 2^{n+1}.
$$
For $n\ge3$ equality holds precisely for a ring. Each row consists of two pairs, one for each of its neighbors in a cyclic order of the rows. Put all four edges between the facing pairs on each consecutive link. There are no other edges.

For one row every choice works. For two rows equality means that the bipartite conflict graph is regular of degree two. In a ring the choices point to the neighboring rows their pairs face. Two arrows cannot point at one another, so the arrows all run in one of the two cyclic directions. Each row still offers two choices. This explains the factor of two in the bound.

## Context

[Buys, Kang and Ozeki, Conjecture 3.1](https://arxiv.org/pdf/2407.04367#page=10) ask about the minimum when the degree bound is $d$ and every row has size $2d$. [Cames van Batenburg, Haxell, Kang and Wdowinski, Conjecture 4](https://arxiv.org/pdf/2611.21966#page=3) state the lower bound $2d^n$. Their [Section 5](https://arxiv.org/pdf/2611.21966#page=10) discusses extremal examples and small orders. We prove the count and classify equality for $d=2$ and arbitrary $n$. The general conjecture remains open.

The proof has three parts. First, replace small sets of rows by edges among the remaining labels. If the count could fail, a smallest example would have to resist every such replacement. Second, use the resulting local restrictions to bound the count by a finite family of inequalities for up to twelve rows and by an entropy inequality above twelve. Third, show that any nonring equality case would have to resist the same replacements. The last step uses a bound on how many edges a replacement could contribute to a ring.

## 1. Removing rows

Assume there is a counterexample with as few rows as possible. Orders one and two are immediate. For three rows there are at most twelve edges and each invalidates four of the 64 choices, leaving at least sixteen.

Delete $k$ rows, where $1\le k\le3$. Outside labels can gain at most as many edges as they lost. Use a fixed probability distribution on such additions. If every independent outside choice $S$ has at least $2^k$ times its survival probability in completions on the deleted rows, summation gives
$$
              N(G)\ \ge\ 2^k\,\mathbb E N(G')\ \ge\ 2^{n+1}. \tag{1}
$$
Here $G'$ denotes the smaller graph after adding edges. It is enough that the comparison hold in sum over groups of outside choices partitioning the possibilities. Either version rules out the configuration under consideration.

An outside label with two neighbors in one row is a **donor** to that row. A link consists of all edges between a given pair of rows. The following arguments include missing edges by padding degree deficits with contacts to dummy labels which are never chosen.

* The [one- and two-row tests and two exceptional deletions](pivots/README.md) show that the pairs hit by donors within one row are empty, two different intersecting pairs or the three pairs of a triangle. A donor on a link of size two lies in a row receiving no donor. Each link has size at most two except for a three-edge path with a prescribed nine-cycle continuation.
* The [nine-cycle analysis](nine/README.md) puts the exceptional links into disjoint blocks of two or three rows. Each block admits a short list of possible external contacts.
* The [restrictions on receiving rows](nine/more/README.md) control links between different blocks and show that at most one row receives three donors. The [two-receiver argument](dtc/linked/README.md) and [mixed case](dtc/linked/mixed.md) show that a row receiving no donor can itself send at most one. These last two arguments group the outside choices in (1).

Each linked proof describes its case enumeration and its finite integer checks. The first two items suffice through ten rows.

## 2. Counting after the reductions

For the smaller orders write $P_j$ for the number of independent choices on $j$ rows, counting the set of rows as part of the choice. From every such assignment count the legal extensions at each vacant row. The sum of these counts is $(j+1)P_{j+1}$. Thus we can telescope weighted extension inequalities from $P_0=1$ to $P_n=N$. The local inequalities are allowed to exchange terms between two rows and between assignments related by changing a single choice. The certificates specify these exchanges, and the checkers verify the required signs after grouping. The only inputs to a block are the contacts activated by the outside choices.

The resulting lower bounds hold **under the structural restrictions**, with the smaller-order estimates used in (1) available. They are strictly larger than the proposed minimum. Rings do not satisfy the restrictions.

| Rows | Lower bound after reductions | Proposed minimum | Argument |
|---:|---:|---:|---|
| 4 | 76 | 32 | [Partial choices](graph-qpfull.md) |
| 5 | 124 | 64 | [Partial choices](graph-qpfull.md) |
| 6 | 271 | 128 | [Partial choices](graph-qpfull.md) |
| 7 | 573 | 256 | [Partial choices](graph-qpfull.md) |
| 8 | 1,136 | 512 | [Partial choices](graph-qpfull.md) |
| 9 | 1,948 | 1,024 | [Partial choices](graph-qpfull.md) |
| 10 | 2,197 | 2,048 | [Partial choices](graph-qpfull.md) |
| 11 | 4,214 | 4,096 | [Additional scores](qpfull/bivar/README.md) |
| 12 | 9,275 | 8,192 | [Changes of one choice](qpfull/bivar/twelve/README.md) |

For $n\ge13$, take a uniform independent transversal, which exists by [Haxell’s theorem](https://arxiv.org/pdf/2611.21966#page=3). Reveal its choices in random row order. The expected information revealed is $\log N$. To lower-bound each term, condition on choices outside a small set of rows around a label and redistribute weights between choices that have the same revealed past. The [entropy calculation](fluxend/README.md) checks the resulting inequalities on stars with at most four rows, accounting for the probability of every relative reveal pattern. It yields
$$
                \log N\ \ge\ n(\log 2+0.053340).
$$
Already $13\cdot0.053340=0.693420>\log 2$. This contradiction covers every remaining order and proves the count.

## 3. Equality

A [separate short calculation](rings/README.md) proves the equality statement through six rows. It counts paths and matchings in the conflict graph on the selected labels. This avoids having to analyze replacements leaving as few as one or two rows.

Take a nonring equality example with $n\ge7$ least possible. It has no complete two-by-two link between pairs of labels. Indeed, contract such a link by discarding the two facing pairs and making the other two pairs a single row. Every choice on the contracted graph lifts at least twice. Equality forces the contracted graph to be a ring. Its merged row has all degrees saturated externally, so no edges between its constituent pairs were discarded. If a facing pair of that ring met both constituent pairs, the two labels of this facing pair would have identical external neighborhoods. Choose one in an independent transversal and take both in the original graph, giving an additional lift. Hence the constituent pairs align with the ring and undoing the contraction simply lengthens it.

Now suppose a replacement proving the first inequality of (1) is available. The count already proved forces **every** positive-probability result to be a ring on $m=n-k\ge4$ rows. If the deleted rows contain $e$ edges between them, the replacement adds at most $4k-e$ edges, since each new edge needs two of at most $8k-2e$ freed incidences. Call edges between surviving labels present before the replacement *old*.

**One row.** Every ring link needs at least one new edge because four old edges would give a complete two-by-two link. A one-row replacement would need at least $m\ge6$ additions and can supply at most four. Consequently the one-row donor restriction holds.

**Two rows with at least two internal edges.** A ring link with three old edges gives a donor in each direction. Two consecutive such links would hit disjoint pairs in their common row, which the one-row restriction forbids. Hence at most $\lfloor m/2\rfloor$ links have three old edges. At least $2m-\lfloor m/2\rfloor\ge8$ additions are needed when $k=2$, whereas at most six are available if $e\ge2$. This establishes two consequences of the [two-row tests](pivots/README.md) before using any three-row test. Every link of exactly three edges has the nine-cycle continuation, and the sender of a donor on a two-edge link receives no donor.

**Counting the old edges more closely.** Fix a cyclic direction in the resulting ring. A link with three old edges must have the form $04,05,14$ between $A=0123$ and $B=4567$ with old cycle
$$
                         0-4-1-a-2-b-6-c-5-0.
$$
The three labels $a,b,c$ all lie in deleted rows. Indeed $a$ meets 1, whose surviving neighbors can only be 4 and 5. The same argument at 5 handles $c$. A surviving $b$ could not meet labels in two different surviving rows. Thus 6 has both its neighbors in deleted rows. In the link following this one at $B$, only 7 can carry old edges. If there were two, 7 would send a donor on a two-edge link although $B$ receives one from 0. This contradicts the preceding paragraph.

Every link with three old edges is therefore followed by one with at most one. These successors are distinct. The total number of old edges is at most $2m$, so the replacement must add at least $2m$ edges. For $k=2$ this requires at least ten and allows at most eight. For $k=3$ and $e\ge5$ this requires at least eight and allows at most seven.

**Finishing the induction.** All three-row deletions in the [pivot](pivots/README.md) and [nine-cycle](nine/README.md) arguments have $e\ge5$. In the latter, the initial three-edge link is accompanied by at least two edges into the third row. The first two reductions in Section 1 thus hold. The strict bounds through ten rows imply $n\ge11$. Now even an arbitrary replacement with $k\le3$ needs at least $2(n-3)\ge16$ additions and supplies at most twelve. All the remaining structural reductions hold as well.

The numerical arguments of Section 2 still apply. Estimates on a smaller rewired graph use the already proved count. In the entropy argument the deletion charges need only have nonnegative expectation. For example $2\mathbb E N(G')/N(G)-1\ge0$ for a single deletion, with the same comparison using four for two deletions. All the final lower bounds are strict. This excludes a nonring equality case and proves the theorem.

## 4. Two consequences

If the rows have sizes $r_i\ge4$, independently choose a uniform four-element subset in each row. The expected count is $N\prod_i(4/r_i)$, so $N\ge2^{n+1}\prod_i(r_i/4)$.

For even $d$, suppose each row of $2d$ labels is partitioned into four classes of size $d/2$, and every class has contacts with at most two other classes in total. Apply the theorem to the graph of classes. Every independent choice there lifts in $(d/2)^n$ ways, giving at least $2d^n$ choices in the original graph. For $n\ge3$ equality requires a ring of classes with all prescribed contacts complete between classes. A missing edge across facing halves would allow its endpoints and a consistent direction along the remaining path, producing an extra choice.

## Verification and attribution

Use Python 3.10 or newer with assertions enabled. From the directory containing this document, run

```sh
python3 -I -B verify-degree-two.py
```

The [runner](verify-degree-two.py) invokes ten checks using the standard library. No optimizer, network access or third-party package is needed. The inequalities use integer arithmetic, including certified bounds for logarithms. The prose supplies the reductions and the reasons the enumerations suffice. This is a computer-assisted proof. Lean verifies only some of its components (the deletion inequality, the exported certificates of `pivots`, `nine` and `nine/more`, and the one-row restriction with its coverage); see the repository README and Section 5.3 of the paper.

Sinity directed the project. OpenAI Codex (GPT-6.3 Astra, including specialist agents) developed the proof, computations, and verification scripts. Anthropic Claude Fable 5.2 contributed mathematical exploration and critical review in the wider project. The small-order argument builds on the idea of counting subgraphs on a trial selection in [BeiningWu’s notes 2903030 and 2903033](https://lefttosolve.com/api/desk/board?problem=independent-transversals-count-at-twice-maximum-degree&since=0). No human mathematical review is claimed.
