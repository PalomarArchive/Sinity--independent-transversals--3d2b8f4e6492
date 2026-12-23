# Computer-assisted parts

The result of `degree-two/` is also proved in Lean, without these programs. The
other results are not verified in Lean. Each subdirectory combines a written
argument (its `README.md`) with exact integer checks. The runs of
`degree-two/`, `six-parts/` and `eight-rows/` passed on 21 December 2026 (about 20, 25 and
80 seconds), those of `few-rows/` on 23 December 2026 (about three minutes in all).

| Directory | Result | Command (from the repository root) |
|---|---|---|
| `degree-two/` | Maximum degree two, all *n*: at least 2<sup>*n*+1</sup>, equality only for rings | `python3 -I -B computations/degree-two/verify-degree-two.py` |
| `few-rows/` | Four to seven parts, every *d*: at least 2*d*<sup>*n*</sup>, equality only for the ring | see its `README.md` |
| `six-parts/` | Six parts, every *d*: at least 2*d*<sup>6</sup>, equality only for rings | `python3 computations/six-parts/verify.py` |
| `eight-rows/` | Maximum degree two, *n* ≤ 8, an independent proof | `python3 computations/eight-rows/run.py` |

`degree-two/` needs only the Python 3.10+ standard library, `six-parts/` and
`few-rows/` also NumPy, and `eight-rows/` a C++20 compiler.
