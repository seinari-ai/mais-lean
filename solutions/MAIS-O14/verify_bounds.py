#!/usr/bin/env python3
"""MAIS-O14: exact membership, file round trips and guard records.
Prepared by Seinari's AI-assisted research group (Talya and Sara).
"""
from fractions import Fraction
from itertools import product
from collections import Counter


# One source for both the term printer and the membership test.
def d(bit, t):
    z = ('*', ('S', ('S', '0')), t)
    return ('S', z) if bit else z


def show(t):
    return t if isinstance(t, str) else '(' + ' '.join(map(show, t)) + ')'


def app(t, w):
    for b in w:
        t = d(b, t)
    return t


def num(n):
    return app('0', map(int, bin(n)[2:])) if n else '0'


COST = tuple(len(show(d(i, 'x'))) - len('x') for i in range(2))
SIGMA = 128


def yes(a, b, sigma=SIGMA):
    """Exact strict test via rational isolating intervals. Unequal costs imply no tie."""
    assert a > 0 and b > 0 and sigma >= 2
    u, v = sorted(COST)
    if u == v:
        return sigma**(a*u) > 2**b
    low, high = Fraction(1), Fraction(2)
    power = sigma**a
    while True:
        if low**b >= power:
            return False
        if high**b <= power:
            return True
        m = (low+high)/2
        if m**v > 1 + m**(v-u):
            high = m
        else:
            low = m


def gamma(n):
    assert n > 0
    bits = bin(n)[2:]
    return '0'*(len(bits)-1) + bits


def addr(n):
    chars = ''
    while True:
        n, a = divmod(n, SIGMA)
        chars = chr(a) + chars
        if not n:
            return 'a' + gamma(len(chars)) + chars


def rel(n):
    return 'r' + gamma(n)


def chunk(i, paths):
    return ('I' + addr(i) + rel(1) + paths[0] + '.' + 'M' + rel(1) + 'f'
            + 'I' + rel(1) + rel(3) + paths[1] + '.' + 'M' + rel(1) + 'f'
            + 'M' + rel(1) + rel(5))


def sub(t, v, u):
    if isinstance(t, str):
        return u if t == v else t
    if t[0] == '@' and t[1] == v:
        return t
    return (t[0], *(sub(x, v, u) for x in t[1:]))


def taut(t, c):
    atom = ('=', t, c)
    return ('>', atom, atom)


def guard(t, c):
    # L is the fixed PA graph with bound arguments y,z; the payload is opaque to UI/MP.
    return ('@', 'y', ('>', ('=', 'y', t), ('@', 'z', ('>', ('=', 'z', c), ('L','y','z')))))


def step(pred, w):
    return ('>', pred('x','c'), pred(app('x',w), ('+', 'c', num(len(w)))))


class Read:
    """Parser and proof checker for the records emitted below. Lines are one-based."""
    def __init__(self, text, initial=()):
        self.it = iter(text)
        self.lines = [None, *initial]
        self.first = None

    def gamma(self):
        n = 0
        while (x := next(self.it)) == '0':
            n += 1
        assert x == '1'
        return int('1'+''.join(next(self.it) for _ in range(n)), 2)

    def address(self):
        kind = next(self.it)
        if kind == 'r':
            i = len(self.lines) - self.gamma()
        elif kind == 'a':
            i = 0
            for _ in range(self.gamma()):
                i = SIGMA*i + ord(next(self.it))
        else:
            assert kind == 'f'
            i = self.first
        assert i and 1 <= i < len(self.lines)
        return i

    def run(self):
        for tag in self.it:
            if tag == '!':
                assert next(self.it, None) is None
                return self.lines[-1]
            first = None
            if tag == 'A':
                # Literal sentential tautologies of the two forms used in this audit.
                payload = ''.join(next(self.it) for _ in range(self.gamma()))
                toks = iter(payload.replace('(', '( ').replace(')', ' )').split())
                def parse():
                    v = next(toks)
                    if v != '(':
                        assert v in ('x','c','0')
                        return v
                    op = next(toks)
                    args = [parse() for _ in range({'S':1, '*':2, '+':2, '=':2, '>':2}[op])]
                    assert next(toks) == ')'
                    return op, *args
                out = parse()
                assert next(toks, None) is None and show(out) == payload
                assert out[0] == '>' and (out[1] == out[2] or
                       (out[2][0] == '>' and out[2][1] == out[2][2]))
            elif tag == 'G':
                name = next(self.it)
                first = self.address()
                out = ('@', name, self.lines[first])
            elif tag == 'I':
                first = self.address()
                h = self.lines[first]
                assert h[0] == '@'
                arg = self.lines[self.address()]
                while (move := next(self.it)) != '.':
                    assert move in '01'
                    arg = arg[(2 if arg[0] == '@' else 1) + int(move)]
                assert not set(show(arg)).intersection('xcyz')
                out = ('>', h, sub(h[2], h[1], arg))
            else:
                assert tag == 'M'
                first = self.address()
                h = self.lines[first]
                assert h[0] == '>' and h[1] == self.lines[self.address()]
                out = h[2]
            self.lines.append(out)
            self.first = first
        raise ValueError('missing terminator')


def literal(t):
    s = show(t)
    return 'A'+gamma(len(s))+s


def check(width, n):
    ws = sorted(product(range(2), repeat=width), key=lambda w: sum(COST[b] for b in w))
    lookup = {w:i+1 for i,w in enumerate(ws)}
    table = ''.join(literal(step(taut,w))+'Gc'+rel(1)+'Gx'+rel(1) for w in ws)
    opened = [('@','x',('@','c',step(guard,w))) for w in ws]
    z = 0
    for k in range(2**(n-1),2**n):
        bits = list(map(int,bin(k)[2:]))
        r = (n-1)%width + 1
        x,c = app('0',bits[:r]), num(r)
        seed = guard(x,c)
        file = table+literal(taut(x,c))
        body = ''
        for j in range(r,n,width):
            w = tuple(bits[j:j+width])
            file += chunk(3*lookup[w], ('00','01'))
            body += chunk(lookup[w], ('001','01001'))
            c = ('+', c, num(width))
        file += '!'
        assert Read(file).run() == taut(num(k), c)
        assert Read(body+'!', opened+[seed]).run() == guard(num(k), c)
        assert len(show(num(k))) == 1 + sum(COST[b] for b in bits)
        z += len(file)
    return z


if __name__ == '__main__':
    print('constructors', [show(d(i,'x')) for i in range(2)], 'increments', COST)
    assert yes(1,1) and yes(1,2) and yes(1,100,128) and not yes(1,100,64)
    print('1/100:', {s:yes(1,100,s) for s in (64,128)})
    print('unit fractions:', Counter(yes(1,b) for b in range(1,301)))
    chars = sum(check(w,n) for w in range(1,5) for n in range(1,9))
    print('closed tautology files and length derivations each:', 4*(2**8-1), 'file characters:', chars)
    q,r = divmod(2**20-1,11)
    assert 1+r+q*11 == 2**20
    print('old failing partition:', (q,r), 'initial length:', r+1, 'final length:', 1+r+q*11)
    print('guard loop at line 1:',len(chunk(1,('001','01001'))), 'characters')
