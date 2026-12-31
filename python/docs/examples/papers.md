# Audited papers

FormalRV rewrites a published resource estimate as one program, compiles it, and lets the resource VM replay the schedule on
a machine with the paper's own numbers. The results come with the package. The qubits that an audit finds are those in use at the peak of the
schedule; the machine may have more.

```{live}
import formalrv as frv

frv.papers
```

```{live}
paper = frv.papers.gidney_2025
print(paper)
```

In a notebook, `frv.papers.gidney_2025` as the last line of a cell is a map of the paper: its program at each layer, what
each operation costs, and where the time goes. The maps are pages of [formalrv.org](https://formalrv.org/gap/) and need the
network.

:::{important}
An audit is an upper bound: the paper's program, compiled in this way. It is no proof that the paper is wrong, or that the
algorithm needs that long. The paper and the audit often count different things, one run or all runs; the text says which.
:::

`frv.designs` holds changed versions that need less:

```{live}
frv.designs
```

## See also

[How an audit works](../concepts/audits.md) ·
[The programs and reports](https://github.com/yezhuoyang/FormalRV/tree/main/FormalRV/Audit)
