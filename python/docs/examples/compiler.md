# Through the compiler

[`done.check()`](../guide/check.md) proves that one compile is right. This page is the general argument: how a specification
that was proved for a program carries over to its compiled forms, layer by layer, and what is left of it when parts of the
hardware fail. The example is the [Deutsch–Jozsa](deutsch-jozsa.md) program.

```{live}
:label: One program and its specification through all layers
import formalrv as frv

frv.proofs.compiler
```

## As text

```{live}
print(frv.proofs.compiler)
```

## See also

[What is proved, checked and assumed](../concepts/trust.md) · [The compiler](../reference/compiler.md)
