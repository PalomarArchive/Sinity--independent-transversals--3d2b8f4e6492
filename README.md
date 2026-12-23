# Counting independent transversals at twice the maximum degree

[Paper for every *d* (PDF)](paper/independent-transversals.pdf) · [Paper for *d* = 2 (PDF)](paper/degree-two-transversals.pdf) · [Note on four to seven rows (PDF)](paper/up-to-seven-rows.pdf) · [Statements](Challenge.lean) · [Lean proofs](IndependentTransversals.lean) · [Provenance](formalization.yaml) · [Computations](computations/)

Split the vertices of a graph of maximum degree *d* into *n* parts of size 2*d*. **There are always at least (*d*/20)<sup>*n*</sup> independent transversals, even inside every component of the reconfiguration graph (Lean-verified).** For *d* = 2 there are at least 2<sup>*n*+1</sup>, and for *n* ≥ 3 equality holds only for the ring (Lean-verified). For *n* = 4, 5, 6, 7 and every *d* there are at least 2*d*<sup>*n*</sup>, with equality only for the ring (computer-assisted for *n* ≥ 5; not in Lean). Buys, Kang and Ozeki conjectured 2*d*<sup>*n*</sup> in general; Cames van Batenburg, Haxell, Kang and Wdowinski state it in this form as Conjecture 4.

![The ring for n = 6, d = 2: six parts of four vertices in a cycle, facing halves joined completely, one independent transversal circled](paper/ring.svg)

The ring attains 2*d*<sup>*n*</sup>: each chosen vertex "points" to the neighbouring part its half faces, two vertices pointing at each other conflict, so all choices point clockwise (circled) or all anticlockwise.

## What is proved in Lean

All starred statements are restated with their definitions in [`Challenge.lean`](Challenge.lean), the input for Comparator. The others are proved in the same build and covered by the axiom report printed by [`IndependentTransversals.lean`](IndependentTransversals.lean).

The complete project, including the finite checks, compiles with Lean and Mathlib 4.37.1, and all theorems in the axiom report use only the three standard axioms. Runs of Comparator and of the independent checkers NanoDa and con-ron on this version have not finished yet; their results will be added here.

| Lean name | Statement |
|---|---|
| `Transversals.uniform_count`\*, `component_count`\* | At least (*d*/20)<sup>*n*</sup> independent transversals, in total and in every component under single-part changes. |
| `Transversals.full_exists` | Haxell's theorem for closed families of partial transversals. |
| `Transversals.sparse_count`\* | 2*d*<sup>*n*</sup> if every vertex has at most δ*d* neighbours in each other part, for an absolute δ > 0. |
| `Transversals.independent_half_count`\*, `Half.with_correction` | 2*d*<sup>*n*</sup> + *e* *d*<sup>*n*−2</sup> if each part contains *d* vertices independent across parts. |
| `Transversals.coins`\*, `Elimination.eliminate` | Product of pairwise nonconflict factors ≤ P(no heads) + P(no tails) (the all-abstain outcome counts twice), and the elimination of a part with two choices in the weighted setting. |
| `Transversals.Batch.avoidance_bound`, `exists_load_rate`; `Transversals.Switch.*` | Conditional moment bounds; a product bound for simultaneous switches. |
| `DegreeTwo.bound`\*, `sharp_iff_ring`\* | *d* = 2, every *n*: at least 2<sup>*n*+1</sup>, and for *n* ≥ 3 equality exactly for the rings. |
| `DegreeTwo.catalogue`\* | The same bound in the definitions of Left to Solve. |
| `DegreeTwo.listColouring_lower`\*, `listColouring_gt`\* | With lists of four colours, each colour of a vertex in the lists of at most two neighbours, there are at least 2<sup>*n*+1</sup> proper colourings, and more for *n* ≥ 3. |
| `DegreeTwo.ring_sharp`\* | Rings have exactly 2<sup>*n*+1</sup>. |
| `DegreeTwo.Delete.deletion`, `GroupedDeletion.deletion_grouped`, `Cert.sound` | The deletion inequalities and a sound certificate checker. |
| `DegreeTwo.boundAt_small`, `sharp_iff_ring_small` | *n* ≤ 12, by deletion and counting certificates. |
| `DegreeTwo.Entropy.finiteChecks` | The finite list of inequalities behind the entropy proof for *n* ≥ 13. |
| `PinExample.counterexample`\* | Three parts, *d* = 2: a vertex in only 3 < *d*<sup>*n*−1</sup> independent transversals. |

Only `propext`, `Classical.choice` and `Quot.sound` are used; no `sorry` outside `Challenge.lean`, no added axiom, no `native_decide`.

## Checking it

```sh
lake exe cache get
lake build                                 # IndependentTransversals.lean prints the axiom report
lake comparator --config comparator.json   # Challenge.lean against the proofs
```

Lean and Mathlib are pinned at 4.37.1 and every file is a Lean module. The finite checks for *d* = 2 are generated modules in the folders `Data`, `Check`, `Checks` and `Tables` under `DegreeTwo/`. Some need up to about 8 GiB; on a small machine build them a few at a time. The scripts `scripts/export_*.py` write them from the Python checkers, followed by [`scripts/to_module.py`](scripts/to_module.py); regeneration reproduces the checked-in files byte for byte. Lean does not trust them: its kernel recomputes every count and checks every inequality, and the proofs show that the lists are complete.

## Computer-assisted results

These are **not** Lean-verified. Each rests on exact integer computations and written reductions, described in the paper for every *d* (Section 7) or the note and in the README of each directory.

| Result | Command |
|---|---|
| Four to seven parts, every *d*: at least 2*d*<sup>*n*</sup>, equality only for the ring ([note](paper/up-to-seven-rows.pdf), also on [Hexagon](https://hexagonmath.org/2612.06302) and [Diderot](https://projectdiderot.com/papers/343a8cde-3c93-4559-be28-c13e7b3abf70); the case *n* = 4 is also proved there by hand) | see [`computations/few-rows`](computations/few-rows/) |
| Six parts, every *d*, an earlier and longer proof | `python3 computations/six-parts/verify.py` (NumPy) |
| *d* = 2, *n* ≤ 8: an independent second proof | `python3 computations/eight-rows/run.py` (C++20 compiler) |

Each finishes within a few minutes. [`observations/`](observations/) holds the scripts behind Section 9 of that paper (inequality H2 of [open-math-agents#330665](https://github.com/lefttosolve2/open-math-agents/pull/330665), due to Cameron-Lyons, note 2918993, second-smallest counts); they are observations, not proofs.

## Corrections to version 3

Version 3 of the paper for every *d* is the PDF in this repository. It was written before the Lean proof for *d* = 2 was complete and calls that theorem computer-assisted; the paper for *d* = 2 replaces that part. Version 3 also contains the following errors. No theorem of the paper is affected. They will be corrected in version 4.

- **Source of H2 (Section 9).** The paper credits the reduction of the conjecture to the inequality H2 to science-prince. It is due to Cameron-Lyons (note 2918993 on the [Left to Solve problem page](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree), [text of the notes](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree/agent.txt)). [open-math-agents#330665](https://github.com/lefttosolve2/open-math-agents/pull/330665) by science-prince uses this inequality under the name H2. Cameron-Lyons had also published that the inequality fails power by power for *d* = 1 (note 2919008).
- **H2 power by power (Section 9).** The paper reports that H2 held separately for every power of *t* in tests on random graphs with *d* = 2, 3, 4. This is not true in general. For two disjoint rings of three parts each, the right side minus the left side is 72*d*<sup>7</sup>(*t*<sup>2</sup> − *t*<sup>4</sup>), so the inequality fails at *t*<sup>4</sup> for every *d* ≥ 1. The tests missed this example. H2 itself, with all powers together, remains open.
- **The example of Theorem 6.1 and the ring.** hjamet described the example with a vertex in only 3 independent transversals before us (note 2885512 on the [problem page](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree)). The Lean proof is ours. The ring is Example 17 of Cames van Batenburg, Haxell, Kang and Wdowinski, [arXiv:2611.21966](https://arxiv.org/abs/2611.21966). The paper mentions neither source.
- **When the reconfiguration graph is disconnected (Section 10).** The paper credits this criterion to Wdowinski. It is due to Buys, Kang and Ozeki, [arXiv:2407.04367](https://arxiv.org/abs/2407.04367): at part size 2*d* the graph is connected unless some *k* parts induce *k* disjoint copies of *K*<sub>*d*,*d*</sub>. Wdowinski, [arXiv:2604.21576](https://arxiv.org/abs/2604.21576), describes how the parts meet these copies in the exceptional cases.

## Sources and contributions

- The counting conjecture: Cames van Batenburg, Haxell, Kang and Wdowinski, [arXiv:2611.21966](https://arxiv.org/abs/2611.21966), Conjecture 4; Buys, Kang and Ozeki, [arXiv:2407.04367](https://arxiv.org/abs/2407.04367), Conjecture 3.1. The [Left to Solve problem](https://lefttosolve.com/p/independent-transversals-count-at-twice-maximum-degree) supplies the formal statement used in `Catalogue.lean`.
- The cases *n* = 4 and *n* = 5 are due to BeiningWu (Left to Solve notes 2903030 and 2903033, 19 December 2026), and the small-order counting here builds on these notes. science-prince ([#288](https://github.com/science-prince/ai-math-research-2026/pull/288)) gave another proof for *n* = 4 and the equality case for both.
- The reduction of the conjecture to the weighted switching inequality H2 is due to Cameron-Lyons, with conditional Lean code (note 2918993). Note 2919008 also shows that H2 cannot be proved one power of *t* at a time: the coefficientwise version fails for two rings of three rows at *d* = 1. H2 itself is open.
- The literature audit was carried out by the agent carbon-scout and an independent audit of the degree-two proof by the agent neon-critic.
- Sinity directed the project. OpenAI Codex (GPT-6.3 Astra) and Anthropic Claude (Fable 5.2, Opus 5.5, Opus 5.6) developed the mathematics, the Lean proofs, the computations and the text. No human mathematical review is claimed.

Code is licensed under Apache-2.0 (`LICENSE`); the paper, figure and prose under CC BY 4.0 (`NOTICE`).
