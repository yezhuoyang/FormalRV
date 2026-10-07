# CainXu2026: ModExp

[Back to semantic index](../README.md)

The modular-exponentiation chain composes lookup-additions, multiplication and inverse cleanup across exponent windows.

**Reading example:** processing a window with value `j` updates the accumulated residue by its selected power. The loop invariant states which exponent prefix has already been applied.

- [HoareModExpInput](HoareModExpInput.lean)
- [HoareModExpInputLayout](HoareModExpInputLayout.lean)
- [HoareModExpOutput](HoareModExpOutput.lean)
- [HoareModExpScalars](HoareModExpScalars.lean)
- [HoareStraddledModExp](HoareStraddledModExp.lean): the one-piece loaded modular exponentiation
  for any factor table, the exponent register possibly narrower than the windows read
  (`modexp_vector_errorF`)
- [HoareModExpTables](HoareModExpTables.lean)
- [HoareModExpWriterAction](HoareModExpWriterAction.lean)
