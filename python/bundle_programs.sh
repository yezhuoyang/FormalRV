#!/bin/sh
# Copy the programs of this checkout into the package, so that a wheel built from it carries them:
#   dune build --root compiler && dune build --root ftq_vm/ocaml && lake build nexpr_canon
#   sh python/bundle_programs.sh && pip wheel ./python --no-deps
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
bin="$root/python/src/formalrv/bin"
suffix=""
case "$(uname -s)" in MINGW* | MSYS* | CYGWIN*) suffix=".exe" ;; esac

# copy SOURCE NAME: SOURCE is the path without the system's suffix for programs.
copy() {
  source="$1"
  [ -f "$source.exe" ] && source="$source.exe"
  cp "$source" "$2$suffix"
  chmod u+w,a+x "$2$suffix"
  strip "$2$suffix"
}

rm -rf "$bin"
mkdir -p "$bin"
cd "$bin"  # `strip` may be a native Windows program, which cannot read an absolute Cygwin path
stages="$root/compiler/_build/default/bin"
copy "$stages/prepare_qppm" formalrv-qppm
copy "$stages/prepare_qec" formalrv-qec
copy "$stages/qec_sys_staged" formalrv-sys
copy "$stages/sys_stim" formalrv-noise
cp "$root"/compiler/test/fixtures/sys_stim/*.noise .
copy "$root/ftq_vm/ocaml/_build/default/resource_vm" formalrv-vm
copy "$root/.lake/build/bin/nexpr_canon" nexpr_canon

# On Windows the programs load GMP from their own folder.
if [ -n "$suffix" ]; then
  cp "$(command -v libgmp-10.dll)" .
fi
ls -l
