# Programs

One class for each language. Every statement is a method that records one line. A class has the statements of its
language, and no others. All four are [documents](#documents).

```{eval-rst}
.. currentmodule:: formalrv

.. autoclass:: Prog
   :inherited-members: Document

.. autoclass:: Qppm
   :inherited-members: Document

.. autoclass:: Qec
   :inherited-members: Document

.. autoclass:: Sys
   :inherited-members: Document
```

## Codes and placements

```{eval-rst}
.. autofunction:: surface

.. autofunction:: shift

.. py:data:: IDENTITY

   The placement that leaves the wires of a gadget where they are.
```

## Documents

```{eval-rst}
.. autoclass:: Document

.. autoclass:: Explorer

.. autofunction:: explore
```
