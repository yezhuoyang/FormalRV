# Third-party software in the `formalrv` wheels

FormalRV is under the [MIT license](https://github.com/yezhuoyang/FormalRV/blob/main/LICENSE). A wheel for one platform also carries compiled
programs and a page editor, which contain the libraries below. Their license texts are in `licenses/`, beside this
file.

| Library | In | License | Source |
|---|---|---|---|
| GMP | every program | LGPL-3.0-or-later (`LGPL-3.txt`, with `GPL-3.txt`) | <https://gmplib.org> |
| Zarith | the compiler and the VM | LGPL-2.0 with the linking exception below (`LGPL-2.txt`) | <https://github.com/ocaml/Zarith> |
| OCaml runtime and standard library | the compiler and the VM | LGPL-2.1 with the linking exception below (`LGPL-2.1.txt`) | <https://github.com/ocaml/ocaml> |
| Lean runtime and libraries | `nexpr_canon` | Apache-2.0 (`Apache-2.0.txt`) | <https://github.com/leanprover/lean4> |
| LLVM libc++ | `nexpr_canon` | Apache-2.0 with LLVM exceptions | <https://github.com/llvm/llvm-project> |
| libuv | `nexpr_canon` | MIT, below | <https://github.com/libuv/libuv> |
| mimalloc | `nexpr_canon` | MIT, below | <https://github.com/microsoft/mimalloc> |
| CodeMirror | the pages | MIT, `formalrv/web/site/assets/vendor/codemirror.LICENSE.txt` | <https://codemirror.net> |

On Linux and macOS GMP is linked into the programs; on Windows they load it from `libgmp-10.dll`. The sources and
build commands of the programs are in the [repository](https://github.com/yezhuoyang/FormalRV): `python/bundle_programs.sh` and
`.github/workflows/python_wheels.yml` rebuild a wheel with another version of GMP.

## Linking exception of OCaml and Zarith

> As a special exception to the GNU Lesser General Public License, you may link, statically or dynamically, a "work
> that uses the OCaml Core System" with a publicly distributed version of the OCaml Core System to produce an
> executable file containing portions of the OCaml Core System, and distribute that executable file under terms of
> your choice, without any of the additional requirements listed in clause 6 of the GNU Lesser General Public
> License. By "a publicly distributed version of the OCaml Core System", we mean either the unmodified OCaml Core
> System as distributed by INRIA, or a modified version of the OCaml Core System that is distributed under the
> conditions defined in clause 2 of the GNU Lesser General Public License. This exception does not however
> invalidate any other reasons why the executable file might be covered by the GNU Lesser General Public License.

Zarith's exception has the same wording, for "the Library" and the GNU Library General Public License.

## libuv and mimalloc

Copyright (c) 2015-present libuv project contributors.
Copyright (c) 2018-2025 Microsoft Corporation, Daan Leijen.

```
Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated
documentation files (the "Software"), to deal in the Software without restriction, including without limitation
the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and
to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of
the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO
THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF
CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS
IN THE SOFTWARE.
```
