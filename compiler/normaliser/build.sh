#!/bin/sh
# Build the verified normaliser without Mathlib and put it where the compiler looks for it,
# `.lake/build/bin/nexpr_canon` at the root of the repository.
set -eu
cd "$(dirname "$0")/../.."
lake -d compiler/normaliser build
mkdir -p .lake/build/bin
cp compiler/normaliser/.lake/build/bin/nexpr_canon* .lake/build/bin/
