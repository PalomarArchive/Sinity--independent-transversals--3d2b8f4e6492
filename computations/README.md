# Computer-assisted parts

The result of `degree-two/` is also proved in Lean, without these programs. The
other results are not verified in Lean. The checks are exact. The written
argument for each is in the `README.md` of its directory or, for
`three-rows/` and `deleting-a-row/`, in the paper.

| Directory | Result | Command (from the repository root) |
|---|---|---|
| `degree-two/` | Maximum degree two, all *n*: at least 2<sup>*n*+1</sup>, equality only for rings | `python3 -I -B computations/degree-two/verify-degree-two.py` |
| `few-rows/` | Four to seven rows, every *d*: at least 2*d*<sup>*n*</sup>, equality only for the ring (Theorem 9.1 of the paper) | in `computations/few-rows`: `gunzip -k full_7.json.gz`, then `python3 symbolic.py 7` and `python3 equality.py 7` (NumPy); independently `python3 second_check.py full_7.json` |
| `eight-rows/` | Maximum degree two, *n* ≤ 8, an independent proof | `python3 computations/eight-rows/run.py` |
| `three-rows/` | The scalar inequality behind Lemma 6.3(a) (Appendix A.2 of the paper): 269 cells in exact fractions, and a second program with 135,758 boxes in integers | `python3 computations/three-rows/ed3cells.py` and `python3 computations/three-rows/ed3check.py` |
| `deleting-a-row/` | A graph with *d* = 3, *n* = 7 whose seventh row cannot be deleted (Section 11 of the paper) | `python3 computations/deleting-a-row/graphb.py` |

`degree-two/` and `three-rows/` need only the Python 3.10+ standard library, `deleting-a-row/`
and `few-rows/` also NumPy, and `eight-rows/` a C++20 compiler. The search for the certificates in
`few-rows/search/` needs NumPy and SciPy.
