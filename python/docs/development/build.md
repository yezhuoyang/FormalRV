# Build from source

```sh
git clone https://github.com/yezhuoyang/FormalRV
cd FormalRV
```

The programs of whole papers are stored with [Git LFS](https://git-lfs.com). `git lfs pull` gets them; the steps below do not
need them.

## The Lean library

[elan](https://lean-lang.org/install/) installs the version of Lean that the file `lean-toolchain` names.

```sh
lake exe cache get      # Mathlib, already built
lake build              # the core library
lake build FormalRV.Targets.All   # also every paper audit; this takes hours
```

The core library needs about 16 GB of memory and disk space for Mathlib. `LEAN_NUM_THREADS=2` uses less memory.

## The compiler and the resource VM

OCaml 5.3 with Dune 3, Zarith and Yojson, for example from [opam](https://opam.ocaml.org):

```sh
opam install dune zarith yojson
lake build nexpr_canon            # the verified normaliser that the compiler calls
(cd compiler && dune build && dune test)
dune build --root ftq_vm/ocaml
dune runtest --root ftq_vm/ocaml
```

## The Python package

```sh
sh python/bundle_programs.sh      # copies the compiler and the VM into the package
pip install -e "./python[dev,notebook]"
pytest python
```

Without the first step, the package finds the programs in the checkout that `FORMALRV_HOME` names, or on `PATH`.

## This documentation

```sh
pip install "./python[docs]"
sphinx-build -W python/docs site
python -m http.server --directory site
```

The build runs every example. Lean's answers are recorded in `python/docs/recorded`, so it needs no library. After a change to
an example with Lean, build once with `FORMALRV_HOME` set to a built checkout, and commit the new record.
