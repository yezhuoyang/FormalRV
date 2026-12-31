# AI agent

Ask in words, in your own notebook. Your agent types cells, runs them in your kernel, and answers. It writes the program,
claims what it does, compiles it and explains. Lean checks the proofs, never the agent.

```python
%load_ext formalrv
```

```python
%%ask
Write a program that teleports a qubit, prove that it is right, and compile it.
```

:::{figure} ../_static/agent.png
:alt: A notebook in JupyterLab. The noise view of a teleportation, with a comment beside a fault, and below it the answer of the agent.

Asked where the teleportation can fail, the agent ran the noise view, wrote comments beside the places, and answered. The
bar at the bottom takes the next question.
:::

## Which agent

FormalRV brings no model and no key. It starts a program that you have already, with your own login:

| `--agent` | |
|---|---|
| `claude` | [Claude Code](https://claude.com/claude-code) |
| `codex` | [Codex](https://github.com/openai/codex) |
| a command | any program that reads a question and prints an answer, with `{config}` in the place of its MCP configuration |

Without `--agent`, the first one that is installed is used.

## Ask

| | |
|---|---|
| `%%ask` and the wish below it, or `%ask WISH` | the next question; it continues the conversation |
| `%ask --new WISH` | begin a new conversation |
| `%%ask --again` | ask once more what has its answer below |
| `%ask --stop` | stop the agent, like an interrupt of the kernel |
| `--model NAME` | its model |
| `--confirm`, `--no-confirm` | whether you are asked before each cell |
| `--cells 30`, `--minutes 20` | limits for one question |

`%ask` alone shows this list. Options stay for the next questions.

## Things to ask

* *Explain the last proof to a physicist, step by step.* The words stand beside the steps of the proof.
* *This proof is too long. Shorten it.* The agent groups the steps; the formulas stay Lean's.
* *Compile the program for a small machine. What limits it?*
* *Which place can fail with the worst effect?*
* *Which audited paper for RSA-2048 needs the least time once it is compiled, and why?*

Every interactive view has a button **Ask** for the step you look at.

## What to know

* **No sandbox.** A cell of the agent can do what you can do. You are asked before a cell that uses the network, starts
  programs or changes files, and with `--confirm` before each one.
* **Your data.** Your question, the cells and their outputs go to the company behind your agent, under your own account.
  FormalRV sends nothing.
* **What is checked.** Theorems are checked by Lean, verdicts by the resource VM. Comments are words of an AI and are marked
  so.

The agent needs Python 3.11 or later and the extra `notebook`. In JupyterLab and Notebook 7 it writes real cells below your
question. Elsewhere it works inside the output of your cell.
