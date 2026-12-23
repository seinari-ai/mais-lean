#!/usr/bin/env python3
"""Independent wire replay of the certificates in PROOF_NOTE.md.

The decoder checks I/Q/A proof trees. The raw PA example uses the four
Hilbert rules of PAbinChecker.lean. Other kernel proofs and the T and M
rules are outside this replay fragment.
"""


def require(test):
    if not test:
        raise ValueError('invalid certificate')


def num(k):
    require(k >= 0)
    return (format(k, 'b') if k else '') + '.'


def bits(s):
    return ''.join(format(c, '08b') for c in s.encode('ascii')) + '.'


def fits(a, b):
    return all(x <= y for x, y in zip(a, b, strict=True))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def comp(a, b):
    x, y, z = a
    return add(tuple(x * i for i in b), (0, y, z))


def price(a, length, k):
    return a[0] * length + a[1] * len(num(k)) + a[2]


def infer(w, ref, guard):
    if w == 'x':
        return 'y', (1, 0, 0)
    e, p = infer(w[1], ref, guard)
    if w[0] == 'Q':
        require(fits(p, guard))
        return ('B', (1, 0), e), add(p, (0, 1, 1))
    f, q = infer(w[2], ref, guard)
    require(w[0] == 'A' and e == f == 'y' and ref != '*')
    require(fits(comp(ref[0], q), guard))
    return ref[1], add(add(p, q), (0, 1, 1))


def open_check(ref, schema, w):
    guard, goal = schema
    e, p = infer(w, ref, guard)
    if goal[0] == 'B':
        (u, v), target = goal[1:]
    else:
        require(goal[0] == 'R' and goal[1][0] == 'S')
        op = goal[1]
        regs = {'s': op, 'i': goal[2]}
        (u, v), target = (1, 0), ('R', regs[op[1]], regs[op[2]])
    require(e == target)
    require(fits(p, comp((u, 0, v), guard)) or
            (u >= 1 and v >= 2 and fits(p, comp((u-1, 1, v-1), guard))))


def instance(e, y, k):
    if e == 'y':
        return y
    if e[0] == 'B':
        u, v = e[1]
        return 'B', u*k + v, instance(e[2], y, k)
    return 'R', e[1], k, e[2], k


class Reader:
    def __init__(self, text):
        self.text = text
        self.i = 0

    def tag(self, allowed):
        require(self.i < len(self.text))
        c = self.text[self.i]
        self.i += 1
        require(c in allowed)
        return c

    def natural(self):
        end = self.text.index('.', self.i)
        digits = self.text[self.i:end]
        self.i = end + 1
        require(not digits.startswith('0') and set(digits) <= {'0', '1'})
        return int(digits or '0', 2)

    def op(self):
        if self.tag('SU') == 'S':
            return 'S' + self.tag('is') + self.tag('is')
        return 'U' + num(self.natural())

    def expr(self):
        tag = self.tag('yBR')
        if tag == 'y':
            return 'y'
        if tag == 'R':
            return tag, self.op(), self.op()
        return tag, (self.natural(), self.natural()), self.expr()

    def schema(self):
        return tuple(self.natural() for _ in range(3)), self.expr()

    def witness(self):
        tag = self.tag('xQA')
        if tag == 'x':
            return 'x'
        if tag == 'Q':
            return 'Q', self.witness()
        return 'A', self.witness(), self.witness()

    def proof(self):
        tag = self.tag('IQA')
        if tag == 'I':
            ref = '*' if self.tag('*D') == '*' else self.schema()
            schema = self.schema()
            open_check(ref, schema, self.witness())
            return 'L', ref, schema
        start = self.i
        a = self.proof()
        if tag == 'Q':
            length = self.i - start
            m = self.natural()
            require(length <= m)
            return 'B', m, a
        require(a[0] == 'L')
        _, ref, (guard, expr) = a
        start = self.i
        y = self.proof()
        length = self.i - start
        k = self.natural()
        require(ref == '*' or y == ('L', ref, ref))
        require(price(guard, length, k) <= k)
        return instance(expr, y, k)


def check(text):
    reader = Reader(text)
    result = reader.proof()
    require(reader.i == len(text))
    return result


def formula(s):
    if isinstance(s, str):
        return s
    return '(' + ' '.join(map(formula, s)) + ')'


def comparison():
    # Each record includes the literal formula. The final field repeats the goal.
    two = 'S', ('S', '0')
    t = '+', ('*', two, 'v.'), two
    extra = '~', ('@', 'v1.', ('~', ('=', ('+', t, ('S', 'v1.')), t)))
    eq = '=', t, t
    le = '>', ('~', extra), eq
    goal = '@', 'v.', le
    records = [('axiom', eq), ('axiom', ('>', eq, le)),
               ('mp', 0, 1, le), ('gen', 2, 'v.', goal)]
    lines = []
    for n, record in enumerate(records):
        tag, *args, a = record
        if tag == 'axiom':
            require((a[0] == '=' and a[1] == a[2]) or
                    (a[0] == '>' and a[2][0] == '>' and a[2][2] == a[1]))
        elif tag == 'mp':
            i, j = args
            require(0 <= i < n and 0 <= j < n)
            require(records[j][-1] == ('>', records[i][-1], a))
        else:
            i, v = args
            require(tag == 'gen' and 0 <= i < n and a == ('@', v, records[i][-1]))
        tokens = [tag] + [num(i) if isinstance(i, int) else i for i in args] + [formula(a)]
        lines.append(' '.join(tokens) + '\n')
    require(records[-1][-1] == goal)
    return 'H' + bits(''.join(lines)) + 'F' + bits(formula(goal))


def main():
    comp_file = comparison()
    require(len(comp_file) == 6820)
    notice = 'I*1...B10.10.B1..yQx'
    j = 'ID10.1.1.RSisSis10.1.1.RSisSisAxx'
    t = ((2, 1, 1), ('R', 'Sis', 'Sis'))
    law = 'L', t, t
    require(len(notice) == 20 and len(j) == 33)
    require(check(notice) == ('L', '*', ((1, 0, 0), ('B', (2, 2), ('B', (1, 0), 'y')))))
    require(check(j) == law)
    for m in [33, 34, 64, 1024, 2**257]:
        q = 'Q' + j + num(m)
        require(check(q) == ('B', m, law) and len(q) <= 2*m + 2)
    bad = [notice[:-1], j + 'x', j.replace('10.', '010.', 1), j[:-3] + 'x',
           j.replace('10.', '1.'), j.replace('RSisSis', 'RSsiSis', 1),
           'Q' + j + num(32), 'A' + j + notice + num(200)]
    bad.extend('A' + j + j + num(k) for k in range(75))
    for text in bad:
        try:
            check(text)
        except ValueError:
            continue
        raise AssertionError('unexpected success: ' + text)
    cases = set(range(75, 1100))
    for n in [11, 32, 64, 111, 1000, 4096]:
        cases.update([2**n-1, 2**n, 2**n+1])
    for k in cases:
        play = 'A' + j + j + num(k)
        require(check(play) == ('R', 'Sis', k, 'Sis', k))
        require(len(play) == 68 + k.bit_length() <= k)
    print('PA comparison: 4 lines,', len(comp_file), 'symbols')
    print('uniform expansion:', len(notice), 'symbols; conditional:', len(j), 'symbols')
    print('play checks:', len(cases), 'accepted;', len(bad), 'expected rejections')
    print('first constructed proof:', 'A' + j + j + num(75))


if __name__ == '__main__':
    main()
