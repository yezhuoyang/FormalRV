# Shor's algorithm

The library proves that Shor's program finds the order of a modulo N with a stated probability. The proof is laid out here
as in a textbook: the claim, then the theorems in order, each with its formula, the lines of the program that it is about,
and the theorems that it uses. It needs no Lean on your computer; the statements are Lean's, recorded with the package.

```{live}
:label: Read it in order, or as a map of which theorem rests on which
import formalrv as frv

frv.proofs.shor
```

## By eigenvectors

The same algorithm, for circuits that are built in Lean, by the eigenvectors of the multiplication by a:

```{live}
:label: The second proof
frv.proofs.shor_by_eigenvectors
```

## One step

```{live}
print(frv.proofs.shor[8])
```

## What is not shown

```{live}
print(frv.proofs.shor)
```

With a built checkout, `frv.proofs.shor.check(frv.Lean())` asks Lean about every statement again. It takes about half a
minute.

## See also

[Shor's algorithm in the library](https://github.com/yezhuoyang/FormalRV/tree/main/FormalRV/Shor) ·
[Audited papers](papers.md): what the optimised versions of this algorithm cost.
