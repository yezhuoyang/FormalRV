#!/usr/bin/env python3
"""Recompile the resource-certified ZZ example without changing checked-in artifacts."""
import argparse
from pathlib import Path
from check_system_corpus_compilation import check_compiled_examples


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, required=True)
    args = parser.parse_args()
    check_compiled_examples(args.compiler, ("QParamPPM/ZZmerge",))


if __name__ == "__main__":
    main()
