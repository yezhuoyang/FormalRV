"""Small independent evaluator for selected natural-number spec definitions.

Test helper only, deliberately refusing unsupported syntax. This is neither the
Lean QParamSpec parser nor a semantic certificate for a whole contract.
"""
import re


class Parser:
    def __init__(self, text):
        token = re.compile(r'\s*(//|>>|[0-9]+|[A-Za-z_]\w*|Σ|[()+*^%,.<=>-])')
        self.tokens = []
        pos = 0
        while pos < len(text):
            match = token.match(text, pos)
            if not match:
                raise ValueError('Unsupported specification expression: ' + text[pos:])
            self.tokens.append(match[1])
            pos = match.end()
        self.tokens.append('<end>')
        self.pos = 0

    def peek(self):
        return self.tokens[self.pos]

    def take(self, expected=None):
        value = self.peek()
        if expected is not None and value != expected:
            raise ValueError(f'Expected {expected}, found {value}')
        self.pos += 1
        return value

    def expr(self, precedence=0):
        first = self.take()
        if first == 'if':
            left = self.expr()
            relation = self.take()
            if relation not in ('<', '='):
                raise ValueError('Unsupported comparison: ' + relation)
            right = self.expr()
            self.take('then')
            yes = self.expr()
            self.take('else')
            result = ('if', relation, left, right, yes, self.expr())
        elif first == 'Σ':
            variable = self.take()
            self.take('<')
            bound = self.expr()
            self.take('.')
            result = ('sum', variable, bound, self.expr())
        elif first == '(':
            result = self.expr()
            self.take(')')
        elif first.isdigit():
            result = int(first)
        elif re.fullmatch(r'[A-Za-z_]\w*', first):
            if self.peek() != '(':
                result = ('var', first)
            else:
                self.take('(')
                args = []
                if self.peek() != ')':
                    args.append(self.expr())
                    while self.peek() == ',':
                        self.take(',')
                        args.append(self.expr())
                self.take(')')
                result = ('call', first, args)
        else:
            raise ValueError('Unsupported token: ' + first)
        powers = {'>>': 5, '+': 10, '-': 10, '*': 20, '//': 20, '%': 20, '^': 30}
        while self.peek() in powers and powers[self.peek()] >= precedence:
            op = self.take()
            right = self.expr(powers[op] + (0 if op == '^' else 1))
            result = (op, result, right)
        return result

    def parse(self):
        result = self.expr()
        self.take('<end>')
        return result


class Definitions:
    def __init__(self, source, names):
        self.defs = {}
        for line in source.splitlines():
            match = re.fullmatch(r'define (\w+)\(([^)]*)\)\s*=\s*(.*)', line)
            if match and match[1] in names:
                if match[1] in self.defs:
                    raise ValueError('Repeated definition')
                self.defs[match[1]] = ([s.strip() for s in match[2].split(',')], Parser(match[3]).parse())
        if self.defs.keys() != set(names):
            raise ValueError('Missing component definition')

    def call(self, name, *args):
        formals, body = self.defs[name]
        if len(formals) != len(args):
            raise ValueError('Definition argument count')
        return self.evaluate(body, dict(zip(formals, args)))

    def evaluate(self, node, env):
        if isinstance(node, int):
            return node
        op, *args = node
        ev = lambda n: self.evaluate(n, env)
        if op == 'var': return env[args[0]]
        if op == 'call': return self.call(args[0], *map(ev, args[1]))
        if op == 'sum':
            return sum(self.evaluate(args[2], env | {args[0]: i}) for i in range(ev(args[1])))
        if op == 'if':
            relation, left, right, yes, no = args
            condition = ev(left) < ev(right) if relation == '<' else ev(left) == ev(right)
            return ev(yes if condition else no)
        a, b = map(ev, args)
        if op == '+': return a + b
        if op == '-': return max(a - b, 0)
        if op == '*': return a * b
        if op == '//': return a // b if b else 0
        if op == '%': return a % b if b else a
        if op == '>>': return a >> b
        if op == '^': return a ** b
        raise ValueError('Unsupported expression: ' + op)
