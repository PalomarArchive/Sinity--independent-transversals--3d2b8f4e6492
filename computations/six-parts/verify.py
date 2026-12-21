"""Run with Python 3.10+ and NumPy, from any working directory."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import motifs
from vertices import vertices
from charges import prices
import faces, saturated


def main():
    motifs.verify()
    lists = [vertices(k) for k in range(4)]
    print("Vertex counts:", *[len(t) for t in lists], flush=True)
    table = prices(lists)
    for k, pts in enumerate(lists):
        reg = [v for v in pts if sum(v) == 12]
        nb = saturated.verify(k, reg, table)
        faces.verify(k, pts, table, nb)
    print("All six-row certificates passed.")


if __name__ == "__main__":
    main()
