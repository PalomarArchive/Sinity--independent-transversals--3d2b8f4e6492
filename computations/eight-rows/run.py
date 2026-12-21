"""Compile and run the finite checks in disposable storage."""
from pathlib import Path
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory
root = Path(__file__).resolve().parent
run([executable, str(root/'motifs.py')], check=True)
with TemporaryDirectory() as t:
    exe = Path(t)/'matrices'
    run(['c++', '-std=c++20', '-O3', '-march=native', str(root/'matrices.cpp'), '-o', str(exe)], check=True)
    run([str(exe)], check=True)
