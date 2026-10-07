"""Natural-number expressions of .sysprog operands, evaluated independently of the VM.

Operators: + - * / % ^, parentheses, names, table reads T[e].  `a - b` is truncated at 0,
`a / 0` is 0 and `a % 0` is a (the listing language's conventions).  `*`, `/`, `%` share one
level and associate to the left; `^` binds tighter and to the right.
"""
import re

_TOKEN = re.compile(r'\s*(\d+|[A-Za-z_][A-Za-z0-9_\']*|[-+*/%^()\[\]])')


def tokenize(text):
    out, pos = [], 0
    text = text.rstrip()
    while pos < len(text):
        m = _TOKEN.match(text, pos)
        if not m:
            raise ValueError('bad expression: %r at %d' % (text, pos))
        out.append(m.group(1))
        pos = m.end()
    return out


class _Parser:
    def __init__(self, tokens, env, tables):
        self.t, self.i, self.env, self.tables = tokens, 0, env, tables

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def take(self, want=None):
        tok = self.peek()
        if tok is None or (want is not None and tok != want):
            raise ValueError('expected %r, found %r' % (want, tok))
        self.i += 1
        return tok

    def sum(self):
        v = self.term()
        while self.peek() in ('+', '-'):
            op = self.take()
            w = self.term()
            v = v + w if op == '+' else max(0, v - w)
        return v

    def term(self):
        v = self.power()
        while self.peek() in ('*', '/', '%'):
            op = self.take()
            w = self.power()
            if op == '*':
                v = v * w
            elif op == '/':
                v = 0 if w == 0 else v // w
            else:
                v = v if w == 0 else v % w
        return v

    def power(self):
        v = self.atom()
        if self.peek() == '^':
            self.take()
            v = v ** self.power()
        return v

    def atom(self):
        tok = self.take()
        if tok == '(':
            v = self.sum()
            self.take(')')
            return v
        if tok.isdigit():
            return int(tok)
        if re.match(r'[A-Za-z_]', tok):
            if self.peek() == '[':
                self.take('[')
                index = self.sum()
                self.take(']')
                table = self.tables[tok]
                if not 0 <= index < len(table):
                    raise IndexError('table %s has no entry %d' % (tok, index))
                return table[index]
            if tok not in self.env:
                raise KeyError('no value for %s' % tok)
            return self.env[tok]
        raise ValueError('unexpected %r' % tok)


def evaluate(text, env=None, tables=None):
    """The value of `text` with names from `env` and tables from `tables`."""
    if isinstance(text, int):
        return text
    p = _Parser(tokenize(str(text)), env or {}, tables or {})
    v = p.sum()
    if p.peek() is not None:
        raise ValueError('trailing %r in %r' % (p.peek(), text))
    return v


_HOLE = re.compile(r'<<(.*?)>>')


def fill(template, env=None, tables=None):
    """A statement template with every `<<expression>>` replaced by its value."""
    return _HOLE.sub(lambda m: str(evaluate(m.group(1), env, tables)), template)


def bare(template):
    """The template with the hole marks removed: the symbolic statement."""
    return _HOLE.sub(lambda m: m.group(1), template)
