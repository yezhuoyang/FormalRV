# ★ THE TOOLCHAIN.  opam is installed per-user via winget and its switch is NOT on the
#   default PATH; `dune build` without this reports "Program ocamlc not found", which reads
#   like a missing dependency rather than a missing PATH entry.  Source this first.
export PATH="/c/Users/yezhu/AppData/Local/opam/4.14.1/bin:/c/Users/yezhu/AppData/Local/Microsoft/WinGet/Packages/OCaml.opam_Microsoft.Winget.Source_8wekyb3d8bbwe:$PATH"
export OPAM_SWITCH_PREFIX='C:\Users\yezhu\AppData\Local\opam\4.14.1'
export CAML_LD_LIBRARY_PATH='C:\Users\yezhu\AppData\Local\opam\4.14.1\lib\stublibs;C:\Users\yezhu\AppData\Local\opam\4.14.1\lib\ocaml\stublibs;C:\Users\yezhu\AppData\Local\opam\4.14.1\lib\ocaml'
