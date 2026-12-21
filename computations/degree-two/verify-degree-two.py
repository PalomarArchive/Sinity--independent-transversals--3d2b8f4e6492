"""Run the finite certificates for parts of size four from a clean interpreter."""
from pathlib import Path
from runpy import run_path

STEPS = (
    'rings/check.py',
    'pivots/check.py',
    'nine/check.py',
    'nine/more/check.py',
    'dtc/linked/check.py',
    'dtc/linked/mixed.py',
    'qpfull/check.py',
    'qpfull/bivar/check.py',
    'qpfull/bivar/twelve/check.py',
    'fluxend/check.py',
)


def main():
    if not __debug__:
        raise SystemExit("Use Python without -O. The certificates rely on assertions.")
    home = Path(__file__).resolve().parent
    for name in STEPS:
        print(f"\nChecking {name}", flush=True)
        run_path(str(home / name), run_name='__main__')
    print("\nAll ten finite checks passed.")


if __name__ == '__main__':
    main()
