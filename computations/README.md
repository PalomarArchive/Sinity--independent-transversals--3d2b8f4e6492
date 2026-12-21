# Computer-assisted parts

Nothing in this directory is verified in Lean. Each subdirectory combines a
written argument (its `README.md`) with exact integer checks. All three runs
passed on 21 December 2026 (about 20, 25 and 80 seconds).

| Directory | Result | Command (from the repository root) |
|---|---|---|
| `degree-two/` | Maximum degree two, all *n*: at least 2<sup>*n*+1</sup>, equality only for rings | `python3 -I -B computations/degree-two/verify-degree-two.py` |
| `six-parts/` | Six parts, every *d*: at least 2*d*<sup>6</sup>, equality only for rings | `python3 computations/six-parts/verify.py` |
| `eight-rows/` | Maximum degree two, *n* ≤ 8, an independent proof | `python3 computations/eight-rows/run.py` |

`degree-two/` needs only the Python 3.10+ standard library, `six-parts/` also
NumPy, and `eight-rows/` a C++20 compiler.
