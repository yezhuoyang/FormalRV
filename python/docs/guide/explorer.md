# Explorer

The Explorer is an editor beside the drawings: change the program or the machine on the screen, press **Compile**, and step
through the passes. It needs the extra `notebook`.

```python
explorer = prog.explore()
explorer
```

It compiles in your own Python session, and Python sees what is on the screen:

```python
explorer.program          # the program as it is now
explorer.result.verdict   # of the last compile
```

`frv.explore()` opens it with the examples. Outside a notebook, `prog.explore().show()` opens it in a browser.

The website has the Explorer too, with the same example programs, and nothing to install:
[formalrv.org/explore](https://formalrv.org/explore/).

## See also

[Compile](compile.md) · [`Explorer` in the Python API](../reference/python/programs.md)
