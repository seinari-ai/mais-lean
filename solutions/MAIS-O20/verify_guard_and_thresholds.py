#!/usr/bin/env python3
"""MAIS-O20: literal files plus auxiliary order and propositional checks.
*Prepared by Seinari's AI-assisted research group (Talya and Sara).*
"""
if not __debug__:
    raise RuntimeError('The verifier requires assertion checking.')
import random
import re
from typing import Dict, List, Set, Tuple


# =============================================================================
# Core Binary Numeral & Macro Utilities
# =============================================================================

def encode_bin(k: int) -> str:
    """Canonical binary numeral built from 0, D(x)=2x, E(x)=2x+1 (3 chars/bit)."""
    if k == 0:
        return "0"
    bits = []
    n = k
    while n > 0:
        bits.append(n & 1)
        n >>= 1
    s = "0"
    for b in reversed(bits):
        s = f"E({s})" if b == 1 else f"D({s})"
    return s


def expand_macros(expr: str, macros: Dict[str, str]) -> str:
    """Expand abbreviation tokens u<bits>; using pre-expanded macro table."""
    return re.sub(r"u[01]+;", lambda m: macros[m.group(0)], expr)


# =============================================================================
# First-Order Enderton Syntax Parser, Capture-Avoiding Substitution & Verifier
# =============================================================================

PA_BIN_ORDER_AXIOMS: Dict[str, str] = {
    "E_ge1": "A(x,Ge(E(x),E(0)))",
    "D_ge1": "A(x,>(Ge(x,E(0)),Ge(D(x),E(0))))",
    "D_mono": "A(x,A(y,>(Ge(x,y),Ge(D(x),D(y)))))",
    "E_mono": "A(x,A(y,>(Ge(x,y),Ge(E(x),D(y)))))",
    "trans": "A(x,A(y,A(z,>(Ge(x,y),>(Gt(y,z),Gt(x,z))))))",
    "E_gt0": "A(x,Gt(E(x),0))",
    "D_gt0": "A(x,>(Gt(x,0),Gt(D(x),0)))",
    "DD_gt": "A(x,A(y,>(Gt(x,y),Gt(D(x),D(y)))))",
    "DE_gt": "A(x,A(y,>(Gt(x,y),Gt(D(x),E(y)))))",
}


def split_top_binary(s: str, prefix: str) -> Tuple[str, str]:
    """Parse `<prefix>(A,B)` into `(A, B)` respecting nested parentheses."""
    head = f"{prefix}("
    assert s.startswith(head) and s.endswith(")"), f"Expected {prefix}(.,.), got: {s[:80]}"
    depth = 0
    for idx in range(len(head), len(s) - 1):
        ch = s[idx]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif ch == "," and depth == 0:
            return s[len(head):idx], s[idx + 1:-1]
    raise ValueError(f"Malformed {prefix}(.,.): {s[:80]}")


def split_top_imp(s: str) -> Tuple[str, str]:
    return split_top_binary(s, ">")


def strip_neg(s: str) -> str:
    assert s.startswith("~(") and s.endswith(")"), f"Not a negation: {s[:80]}"
    return s[2:-1]


def split_top_forall(s: str) -> Tuple[str, str]:
    v, body = split_top_binary(s, "A")
    assert v in ("x", "y", "z"), f"Invalid bound variable: {v}"
    return v, body


def term_free_vars(t: str) -> Set[str]:
    """Iterative free-variable collector for binary-arithmetic terms (arbitrary depth)."""
    i, j = 0, len(t)
    while j - i >= 3 and (t[i:i + 2] == "D(" or t[i:i + 2] == "E(") and t[j - 1] == ")":
        i += 2
        j -= 1
    core = t[i:j]
    if core == "0":
        return set()
    if core in ("x", "y", "z"):
        return {core}
    raise ValueError(f"Invalid binary-arithmetic term: {t[:60]}")


def subst_term(t: str, var: str, repl: str) -> str:
    """Iterative exact syntactic substitution `t[var := repl]` on binary-arithmetic terms."""
    i, j = 0, len(t)
    while j - i >= 3 and (t[i:i + 2] == "D(" or t[i:i + 2] == "E(") and t[j - 1] == ")":
        i += 2
        j -= 1
    core = t[i:j]
    if core == "0":
        return t
    if core in ("x", "y", "z"):
        if core == var:
            return t[:i] + repl + t[j:]
        return t
    raise ValueError(f"Invalid binary-arithmetic term: {t[:60]}")


def subst_formula(f: str, var: str, repl: str) -> str:
    """Capture-avoiding syntactic substitution `f[var := repl]` on first-order formulas."""
    if f.startswith(">("):
        a, b = split_top_imp(f)
        return f">({subst_formula(a, var, repl)},{subst_formula(b, var, repl)})"
    if f.startswith("~("):
        return f"~({subst_formula(strip_neg(f), var, repl)})"
    if f.startswith("A("):
        v, body = split_top_forall(f)
        if v == var:
            return f
        assert v not in term_free_vars(repl), f"Variable capture of {v} substituting {repl}"
        return f"A({v},{subst_formula(body, var, repl)})"
    if f.startswith("Ge("):
        s, t = split_top_binary(f, "Ge")
        return f"Ge({subst_term(s, var, repl)},{subst_term(t, var, repl)})"
    if f.startswith("Gt("):
        s, t = split_top_binary(f, "Gt")
        return f"Gt({subst_term(s, var, repl)},{subst_term(t, var, repl)})"
    raise ValueError(f"Unknown first-order formula form: {f[:80]}")


def check_formula(f: str) -> None:
    if f.startswith('A('):
        check_formula(split_top_forall(f)[1])
    elif f.startswith('~('):
        check_formula(strip_neg(f))
    elif f.startswith('>('):
        for a in split_top_imp(f):
            check_formula(a)
    elif f.startswith(('Ge(', 'Gt(')):
        for t in split_top_binary(f, f[:2]):
            term_free_vars(t)
    else:
        raise ValueError('Bad formula: ' + f[:60])


class EndertonBuilder:
    """
    Constructs order-extended Enderton Hilbert proof files with nested
    string abbreviations `def u<bits>;:=<rhs>` and record types:
      AX  (fixed order-theory binary-order axiom)
      P1, P2, P3 (Enderton propositional axiom schemas)
      Q2  (Enderton universal instantiation schema `A(v,F) -> F[v:=t]`)
      MP  (modus ponens)
      GEN (universal generalization)
      HYP (local hypothesis, used only for Part 2 combinator derivations)
    """

    def __init__(self) -> None:
        self.lines: List[str] = []
        self.steps: List[Tuple[str, str]] = []
        self.macros: Dict[str, str] = {}
        self.next_id: int = 0

    @staticmethod
    def imp(a: str, b: str) -> str:
        return f">({a},{b})"

    @staticmethod
    def neg(a: str) -> str:
        return f"~({a})"

    @staticmethod
    def conj(a: str, b: str) -> str:
        return f"~(>({a},~({b})))"

    @staticmethod
    def forall(v: str, body: str) -> str:
        return f"A({v},{body})"

    def define(self, rhs: str) -> str:
        tok = f"u{bin(self.next_id)[2:]};"
        self.next_id += 1
        self.lines.append(f"def {tok}:={rhs}")
        self.macros[tok] = expand_macros(rhs, self.macros)
        return tok

    def hyp(self, f: str) -> int:
        idx = len(self.steps)
        self.lines.append(f"HYP {f}")
        self.steps.append(("HYP", f))
        return idx

    def ax(self, name: str, f: str) -> int:
        idx = len(self.steps)
        self.lines.append(f"AX {name} {f}")
        self.steps.append((f"AX {name}", f))
        return idx

    def p1(self, a: str, b: str) -> int:
        f = self.imp(a, self.imp(b, a))
        idx = len(self.steps)
        self.lines.append(f"P1 {f}")
        self.steps.append(("P1", f))
        return idx

    def p2(self, a: str, b: str, c: str) -> int:
        f = self.imp(self.imp(a, self.imp(b, c)), self.imp(self.imp(a, b), self.imp(a, c)))
        idx = len(self.steps)
        self.lines.append(f"P2 {f}")
        self.steps.append(("P2", f))
        return idx

    def p3(self, a: str, b: str) -> int:
        f = self.imp(self.imp(self.neg(b), self.neg(a)), self.imp(a, b))
        idx = len(self.steps)
        self.lines.append(f"P3 {f}")
        self.steps.append(("P3", f))
        return idx

    def q2(self, var: str, term: str, body: str, inst_body: str) -> int:
        f = self.imp(self.forall(var, body), inst_body)
        idx = len(self.steps)
        self.lines.append(f"Q2 {var} {term} {f}")
        self.steps.append((f"Q2 {var} {term}", f))
        return idx

    def mp(self, i_imp: int, i_ant: int, concl: str) -> int:
        idx = len(self.steps)
        self.lines.append(f"MP {i_imp} {i_ant} {concl}")
        self.steps.append((f"MP {i_imp} {i_ant}", concl))
        return idx

    def gen(self, var: str, i_body: int, body: str) -> int:
        f = self.forall(var, body)
        idx = len(self.steps)
        self.lines.append(f"GEN {var} {i_body} {f}")
        self.steps.append((f"GEN {var} {i_body}", f))
        return idx

    def ui(self, i_all: int, var: str, term: str, body: str, inst_body: str) -> int:
        """Emit literal Enderton Q2 + MP to instantiate `A(var, body)` at `term`."""
        i_q2 = self.q2(var, term, body, inst_body)
        return self.mp(i_q2, i_all, inst_body)

    # Derived Hilbert combinators (every step emits literal P1/P2/P3/MP records)
    def scomb(self, a: str, b: str, c: str, i_abc: int, i_ab: int) -> int:
        i_p2 = self.p2(a, b, c)
        i_mid = self.mp(i_p2, i_abc, self.imp(self.imp(a, b), self.imp(a, c)))
        return self.mp(i_mid, i_ab, self.imp(a, c))

    def comp(self, a: str, b: str, c: str, i_ab: int, i_bc: int) -> int:
        i_p1 = self.p1(self.imp(b, c), a)
        i_abc = self.mp(i_p1, i_bc, self.imp(a, self.imp(b, c)))
        return self.scomb(a, b, c, i_abc, i_ab)

    def ident(self, a: str) -> int:
        aa = self.imp(a, a)
        i1 = self.p1(a, aa)
        i2 = self.p1(a, a)
        return self.scomb(a, aa, a, i1, i2)

    def exfalso(self, x: str, y: str) -> int:
        nx = self.neg(x)
        ny = self.neg(y)
        i1 = self.p1(nx, ny)
        i2 = self.p3(x, y)
        return self.comp(nx, self.imp(ny, nx), self.imp(x, y), i1, i2)

    def dne(self, x: str) -> int:
        nx = self.neg(x)
        nnx = self.neg(nx)
        nnnx = self.neg(nnx)
        i_ef = self.exfalso(nx, nnnx)
        i_p3 = self.p3(nnx, x)
        i_c = self.comp(nnx, self.imp(nx, nnnx), self.imp(nnx, x), i_ef, i_p3)
        return self.scomb(nnx, nnx, x, i_c, self.ident(nnx))

    def dni(self, x: str) -> int:
        nx = self.neg(x)
        nnx = self.neg(nx)
        i_dne = self.dne(nx)
        i_p3 = self.p3(x, nnx)
        return self.mp(i_p3, i_dne, self.imp(x, nnx))

    def mp_comb(self, a: str, c: str) -> int:
        """Derives a -> ((a -> c) -> c)."""
        ac = self.imp(a, c)
        i_p2 = self.p2(ac, a, c)
        i_id = self.ident(ac)
        i_m = self.mp(i_p2, i_id, self.imp(self.imp(ac, a), self.imp(ac, c)))
        i_p1 = self.p1(a, ac)
        return self.comp(a, self.imp(ac, a), self.imp(ac, c), i_p1, i_m)

    def conj_intro(self, a: str, b: str) -> int:
        """Derives a -> (b -> (a & b)) where a & b := ~(>(a,~(b)))."""
        nb = self.neg(b)
        anb = self.imp(a, nb)
        nanb = self.neg(anb)
        nnanb = self.neg(nanb)
        i1 = self.mp_comb(a, nb)
        i_dne = self.dne(anb)
        i_w = self.p1(self.imp(anb, nb), nnanb)
        i_p2 = self.p2(nnanb, anb, nb)
        i_c1 = self.comp(
            self.imp(anb, nb),
            self.imp(nnanb, self.imp(anb, nb)),
            self.imp(self.imp(nnanb, anb), self.imp(nnanb, nb)),
            i_w, i_p2,
        )
        i_p1_d2 = self.p1(self.imp(nnanb, anb), self.imp(anb, nb))
        i_dne_lift = self.mp(i_p1_d2, i_dne, self.imp(self.imp(anb, nb), self.imp(nnanb, anb)))
        i_pre = self.scomb(
            self.imp(anb, nb),
            self.imp(nnanb, anb),
            self.imp(nnanb, nb),
            i_c1, i_dne_lift,
        )
        i2 = self.comp(a, self.imp(anb, nb), self.imp(nnanb, nb), i1, i_pre)
        i_p3 = self.p3(b, nanb)
        return self.comp(a, self.imp(nnanb, nb), self.imp(b, nanb), i2, i_p3)

    def conj_diag(self, a: str) -> int:
        """Derives a -> (a & a)."""
        i_ci = self.conj_intro(a, a)
        return self.scomb(a, a, self.conj(a, a), i_ci, self.ident(a))

    def conj_elim_l(self, a: str, b: str) -> int:
        """Derives (a & b) -> a."""
        nb = self.neg(b)
        anb = self.imp(a, nb)
        i1 = self.exfalso(a, nb)
        i2 = self.dni(anb)
        i3 = self.comp(self.neg(a), anb, self.neg(self.neg(anb)), i1, i2)
        i_p3 = self.p3(self.neg(anb), a)
        return self.mp(i_p3, i3, self.imp(self.neg(anb), a))

    def conj_elim_r(self, a: str, b: str) -> int:
        """Derives (a & b) -> b."""
        nb = self.neg(b)
        anb = self.imp(a, nb)
        i1 = self.p1(nb, a)
        i2 = self.dni(anb)
        i3 = self.comp(nb, anb, self.neg(self.neg(anb)), i1, i2)
        i_p3 = self.p3(self.neg(anb), b)
        return self.mp(i_p3, i3, self.imp(self.neg(anb), b))

    def conj_comm(self, a: str, b: str) -> int:
        """Derives (a & b) -> (b & a)."""
        ab = self.conj(a, b)
        ba = self.conj(b, a)
        i_el = self.conj_elim_l(a, b)
        i_er = self.conj_elim_r(a, b)
        i_ci = self.conj_intro(b, a)
        i_mid = self.comp(ab, b, self.imp(a, ba), i_er, i_ci)
        return self.scomb(ab, a, ba, i_mid, i_el)

    @property
    def symbol_length(self) -> int:
        return sum(len(line) + 1 for line in self.lines)


def verify_enderton_proof(lines: List[str], allow_hyp: bool = False) -> Tuple[List[str], str, int]:
    """
    Strictly expand all nested abbreviations and verify EVERY SINGLE LINE
    against order-extended Enderton Hilbert records (def, AX, P1, P2, P3, Q2, MP, GEN,
    plus HYP when `allow_hyp=True`). ZERO skipped lines, ZERO macro rules, ZERO oracles.
    Returns (expanded_hyps, expanded_conclusion, symbol_length).
    """
    macros: Dict[str, str] = {}
    proved: List[str] = []
    hyps: List[str] = []
    for line_no, line in enumerate(lines, 1):
        assert line and all(33 <= ord(c) <= 126 for c in line if c != " ") and "  " not in line and line == line.strip()
        if not line.startswith("def "):
            fields = {"HYP": 2, "P1": 2, "P2": 2, "P3": 2, "Q2": 4, "AX": 3, "MP": 4, "GEN": 4}
            assert len(line.split(" ")) == fields.get(line.split(" ", 1)[0])
        if not line.startswith('def '):
            check_formula(expand_macros(line.rsplit(' ', 1)[-1], macros))
        if line.startswith("def "):
            tok, rhs = line[4:].split(":=", 1)
            assert re.fullmatch(r"u(0|1[01]*);", tok)
            assert tok not in macros, f"Line {line_no}: duplicate macro {tok}"
            macros[tok] = expand_macros(rhs, macros)
        elif line.startswith("HYP "):
            assert allow_hyp, f"Line {line_no}: HYP disallowed in closed proof"
            f = expand_macros(line[4:], macros)
            hyps.append(f)
            proved.append(f)
        elif line.startswith("AX "):
            parts = line.split(" ", 2)
            name, raw_f = parts[1], parts[2]
            f = expand_macros(raw_f, macros)
            assert name in PA_BIN_ORDER_AXIOMS, f"Line {line_no}: unknown axiom {name}"
            assert f == PA_BIN_ORDER_AXIOMS[name], (
                f"Line {line_no}: axiom {name} mismatch:\n  got: {f[:80]}\n  exp: {PA_BIN_ORDER_AXIOMS[name]}"
            )
            proved.append(f)
        elif line.startswith("P1 "):
            f = expand_macros(line[3:], macros)
            a, rhs = split_top_imp(f)
            _, a2 = split_top_imp(rhs)
            assert a == a2, f"Line {line_no}: invalid P1: {f[:80]}"
            proved.append(f)
        elif line.startswith("P2 "):
            f = expand_macros(line[3:], macros)
            lhs, rhs = split_top_imp(f)
            a, bc = split_top_imp(lhs)
            b, c = split_top_imp(bc)
            ab, ac = split_top_imp(rhs)
            a2, b2 = split_top_imp(ab)
            a3, c2 = split_top_imp(ac)
            assert a == a2 == a3 and b == b2 and c == c2, f"Line {line_no}: invalid P2: {f[:80]}"
            proved.append(f)
        elif line.startswith("P3 "):
            f = expand_macros(line[3:], macros)
            lhs, rhs = split_top_imp(f)
            nb, na = split_top_imp(lhs)
            a, b = split_top_imp(rhs)
            assert strip_neg(nb) == b and strip_neg(na) == a, f"Line {line_no}: invalid P3: {f[:80]}"
            proved.append(f)
        elif line.startswith("Q2 "):
            parts = line.split(" ", 3)
            var, raw_term, raw_f = parts[1], parts[2], parts[3]
            term = expand_macros(raw_term, macros)
            term_free_vars(term)
            f = expand_macros(raw_f, macros)
            ant, concl = split_top_imp(f)
            v2, body = split_top_forall(ant)
            assert v2 == var, f"Line {line_no}: Q2 var mismatch {v2} != {var}"
            expected = subst_formula(body, var, term)
            assert concl == expected, (
                f"Line {line_no}: invalid Q2 substitution for {var}:={term[:40]}"
            )
            proved.append(f)
        elif line.startswith("MP "):
            parts = line.split(" ", 3)
            i_imp, i_ant = int(parts[1]), int(parts[2])
            concl = expand_macros(parts[3], macros)
            assert 0 <= i_imp < len(proved) and 0 <= i_ant < len(proved)
            ant_exp, concl_exp = split_top_imp(proved[i_imp])
            assert ant_exp == proved[i_ant] and concl_exp == concl, (
                f"Line {line_no}: invalid MP({i_imp},{i_ant})"
            )
            proved.append(concl)
        elif line.startswith("GEN "):
            parts = line.split(" ", 3)
            var, i_body, raw_f = parts[1], int(parts[2]), parts[3]
            assert var in ("x", "y", "z"), f"Line {line_no}: invalid GEN var {var}"
            f = expand_macros(raw_f, macros)
            assert not hyps and 0 <= i_body < len(proved)
            v2, body = split_top_forall(f)
            assert v2 == var and body == proved[i_body], f"Line {line_no}: invalid GEN"
            proved.append(f)
        else:
            raise ValueError(f"Line {line_no}: unknown record: {line}")
    sym_len = sum(len(line) + 1 for line in lines)
    return hyps, proved[-1], sym_len


# =============================================================================
# Part 1: Order-extended Enderton Guard Proof Generator & Strict Verifier
# =============================================================================

def build_guard_proof(k: int, k1: int) -> Tuple[int, int, str]:
    """
    Construct and strictly verify a CLOSED order-extended Enderton Hilbert proof
    of `Gt(encode_bin(k), encode_bin(k1))` for any k >= 2^b > k1, using nested
    abbreviations and repeated squaring for the j trailing zeros of m = k // 2^b.
    Every single line is a literal AX / P1 / P2 / P3 / Q2 / MP / GEN / def record.
    Returns (symbol_length, num_proof_lines, expanded_conclusion).
    """
    b = max(1, k1.bit_length())
    if (1 << b) <= k1:
        b += 1
    assert k >= (1 << b), f"Requires k={k} >= 2^{b}={1<<b} > k1={k1}"

    m = k >> b
    r = k & ((1 << b) - 1)
    assert m >= 1
    j = 0
    tmp = m
    while (tmp & 1) == 0:
        j += 1
        tmp >>= 1
    u = tmp >> 1
    assert (1 << b) * ((1 << j) * (2 * u + 1)) + r == k

    B = EndertonBuilder()
    one_tok = B.define("E(0)")

    # Step 1: abbreviate u_bar ONCE and derive Ge(E(u_bar), E(0)) via AX E_ge1 + Q2 + MP
    v_tok = B.define(encode_bin(u))
    w_tok = B.define(f"E({v_tok})")
    i_ax_e1 = B.ax("E_ge1", f"A(x,Ge(E(x),{one_tok}))")
    i_w_ge1 = B.ui(i_ax_e1, "x", v_tok, f"Ge(E(x),{one_tok})", f"Ge({w_tok},{one_tok})")

    # Step 2: repeated squaring for T_t : A(x, >(Ge(x,E(0)), Ge(D^{2^t}(x),E(0))))
    # using literal Q2 + MP + comp (P1, P2, 3 MP) + GEN
    if j > 0:
        J = j.bit_length() - 1
        a_toks = [B.define("D(")]
        b_toks = [B.define(")")]
        g0 = B.define(f"Ge(x,{one_tok})")
        t_bodies: List[str] = []
        t_idxs: List[int] = []

        # Base T_0 = AX D_ge1
        t0_body = B.define(B.imp(g0, f"Ge({a_toks[0]}x{b_toks[0]},{one_tok})"))
        i_t0 = B.ax("D_ge1", B.forall("x", t0_body))
        t_bodies.append(t0_body)
        t_idxs.append(i_t0)

        for t in range(J):
            a_next = B.define(f"{a_toks[t]}{a_toks[t]}")
            b_next = B.define(f"{b_toks[t]}{b_toks[t]}")
            a_toks.append(a_next)
            b_toks.append(b_next)

            mid_term = B.define(f"{a_toks[t]}x{b_toks[t]}")
            nxt_term = B.define(f"{a_next}x{b_next}")
            g1 = B.define(f"Ge({mid_term},{one_tok})")
            g2 = B.define(f"Ge({nxt_term},{one_tok})")

            # Instantiate T_t at x -> >(g0, g1)
            i_1 = B.ui(t_idxs[t], "x", "x", t_bodies[t], B.imp(g0, g1))
            # Instantiate T_t at mid_term -> >(g1, g2)
            i_2 = B.ui(t_idxs[t], "x", mid_term, t_bodies[t], B.imp(g1, g2))
            # Literal Enderton syllogism (P1 + P2 + 3 MP) -> >(g0, g2)
            i_comp = B.comp(g0, g1, g2, i_1, i_2)
            # Literal Enderton GEN -> A(x, >(g0, g2))
            next_body = B.define(B.imp(g0, g2))
            i_next = B.gen("x", i_comp, next_body)
            t_bodies.append(next_body)
            t_idxs.append(i_next)

        # Step 3: assemble D^j(w_tok) using binary digits of j via literal Q2 + MP + MP
        for t in range(J + 1):
            if (j >> t) & 1:
                w_new = B.define(f"{a_toks[t]}{w_tok}{b_toks[t]}")
                imp_inst = B.imp(f"Ge({w_tok},{one_tok})", f"Ge({w_new},{one_tok})")
                i_imp = B.ui(t_idxs[t], "x", w_tok, t_bodies[t], imp_inst)
                i_w_ge1 = B.mp(i_imp, i_w_ge1, f"Ge({w_new},{one_tok})")
                w_tok = w_new

    # Step 4: append the b trailing bits of r (MSB to LSB) deriving Ge(y_tok, 2^b)
    # Record p_toks[0..b] = encode_bin(2^0), ..., encode_bin(2^b) for reuse in Step 5
    i_ax_d_mono = None
    i_ax_e_mono = None
    y_tok = w_tok
    p_toks = [one_tok]
    i_y_ge_p = i_w_ge1
    for idx in range(b - 1, -1, -1):
        bit = (r >> idx) & 1
        p_cur = p_toks[-1]
        y_next = B.define(f"E({y_tok})" if bit == 1 else f"D({y_tok})")
        p_next = B.define(f"D({p_cur})")
        if bit == 1:
            if i_ax_e_mono is None:
                i_ax_e_mono = B.ax("E_mono", "A(x,A(y,>(Ge(x,y),Ge(E(x),D(y)))))")
            i_step1 = B.ui(
                i_ax_e_mono, "x", y_tok,
                "A(y,>(Ge(x,y),Ge(E(x),D(y))))",
                f"A(y,>(Ge({y_tok},y),Ge({y_next},D(y))))",
            )
            i_step2 = B.ui(
                i_step1, "y", p_cur,
                f">(Ge({y_tok},y),Ge({y_next},D(y)))",
                f">(Ge({y_tok},{p_cur}),Ge({y_next},{p_next}))",
            )
        else:
            if i_ax_d_mono is None:
                i_ax_d_mono = B.ax("D_mono", "A(x,A(y,>(Ge(x,y),Ge(D(x),D(y)))))")
            i_step1 = B.ui(
                i_ax_d_mono, "x", y_tok,
                "A(y,>(Ge(x,y),Ge(D(x),D(y))))",
                f"A(y,>(Ge({y_tok},y),Ge({y_next},D(y))))",
            )
            i_step2 = B.ui(
                i_step1, "y", p_cur,
                f">(Ge({y_tok},y),Ge({y_next},D(y)))",
                f">(Ge({y_tok},{p_cur}),Ge({y_next},{p_next}))",
            )
        i_y_ge_p = B.mp(i_step2, i_y_ge_p, f"Ge({y_next},{p_next})")
        y_tok = y_next
        p_toks.append(p_next)

    # Step 5: literal Enderton bit-by-bit derivation of Gt(2^b, k1) from fixed order-theory
    # binary-order axioms (E_gt0, D_gt0, DD_gt, DE_gt) — ZERO `arith` oracle!
    i_ax_e_gt0 = B.ax("E_gt0", "A(x,Gt(E(x),0))")
    i_p_gt_q = B.ui(i_ax_e_gt0, "x", "0", "Gt(E(x),0)", f"Gt({p_toks[0]},0)")
    q_val = 0
    q_tok = "0"
    i_ax_d_gt0 = None
    i_ax_dd_gt = None
    i_ax_de_gt = None

    for step_i in range(b):
        bit = (k1 >> (b - 1 - step_i)) & 1
        p_cur = p_toks[step_i]
        p_nxt = p_toks[step_i + 1]
        if q_val == 0 and bit == 0:
            if i_ax_d_gt0 is None:
                i_ax_d_gt0 = B.ax("D_gt0", "A(x,>(Gt(x,0),Gt(D(x),0)))")
            i_imp = B.ui(
                i_ax_d_gt0, "x", p_cur,
                ">(Gt(x,0),Gt(D(x),0))",
                f">(Gt({p_cur},0),Gt({p_nxt},0))",
            )
            i_p_gt_q = B.mp(i_imp, i_p_gt_q, f"Gt({p_nxt},0)")
        elif bit == 1:
            if i_ax_de_gt is None:
                i_ax_de_gt = B.ax("DE_gt", "A(x,A(y,>(Gt(x,y),Gt(D(x),E(y)))))")
            q_nxt = one_tok if q_val == 0 else B.define(f"E({q_tok})")
            i_s1 = B.ui(
                i_ax_de_gt, "x", p_cur,
                "A(y,>(Gt(x,y),Gt(D(x),E(y))))",
                f"A(y,>(Gt({p_cur},y),Gt({p_nxt},E(y))))",
            )
            i_s2 = B.ui(
                i_s1, "y", q_tok,
                f">(Gt({p_cur},y),Gt({p_nxt},E(y)))",
                f">(Gt({p_cur},{q_tok}),Gt({p_nxt},{q_nxt}))",
            )
            i_p_gt_q = B.mp(i_s2, i_p_gt_q, f"Gt({p_nxt},{q_nxt})")
            q_tok = q_nxt
            q_val = 2 * q_val + 1
        else:
            if i_ax_dd_gt is None:
                i_ax_dd_gt = B.ax("DD_gt", "A(x,A(y,>(Gt(x,y),Gt(D(x),D(y)))))")
            q_nxt = B.define(f"D({q_tok})")
            i_s1 = B.ui(
                i_ax_dd_gt, "x", p_cur,
                "A(y,>(Gt(x,y),Gt(D(x),D(y))))",
                f"A(y,>(Gt({p_cur},y),Gt({p_nxt},D(y))))",
            )
            i_s2 = B.ui(
                i_s1, "y", q_tok,
                f">(Gt({p_cur},y),Gt({p_nxt},D(y)))",
                f">(Gt({p_cur},{q_tok}),Gt({p_nxt},{q_nxt}))",
            )
            i_p_gt_q = B.mp(i_s2, i_p_gt_q, f"Gt({p_nxt},{q_nxt})")
            q_tok = q_nxt
            q_val = 2 * q_val

    assert q_val == k1
    p_top = p_toks[b]

    # Step 6: chain Ge(y_tok, p_top) and Gt(p_top, q_tok) via AX trans (3 Q2 + 5 MP)
    i_ax_tr = B.ax("trans", "A(x,A(y,A(z,>(Ge(x,y),>(Gt(y,z),Gt(x,z))))))")
    i_t1 = B.ui(
        i_ax_tr, "x", y_tok,
        "A(y,A(z,>(Ge(x,y),>(Gt(y,z),Gt(x,z)))))",
        f"A(y,A(z,>(Ge({y_tok},y),>(Gt(y,z),Gt({y_tok},z)))))",
    )
    i_t2 = B.ui(
        i_t1, "y", p_top,
        f"A(z,>(Ge({y_tok},y),>(Gt(y,z),Gt({y_tok},z))))",
        f"A(z,>(Ge({y_tok},{p_top}),>(Gt({p_top},z),Gt({y_tok},z))))",
    )
    i_t3 = B.ui(
        i_t2, "z", q_tok,
        f">(Ge({y_tok},{p_top}),>(Gt({p_top},z),Gt({y_tok},z)))",
        f">(Ge({y_tok},{p_top}),>(Gt({p_top},{q_tok}),Gt({y_tok},{q_tok})))",
    )
    i_t4 = B.mp(i_t3, i_y_ge_p, f">(Gt({p_top},{q_tok}),Gt({y_tok},{q_tok}))")
    B.mp(i_t4, i_p_gt_q, f"Gt({y_tok},{q_tok})")

    # Strictly verify EVERY SINGLE LINE as a closed order-extended Enderton proof (allow_hyp=False)
    hyps, concl, sym_len = verify_enderton_proof(B.lines, allow_hyp=False)
    assert not hyps
    expected_concl = f"Gt({encode_bin(k)},{encode_bin(k1)})"
    assert concl == expected_concl, f"Conclusion mismatch: {concl[:80]} != {expected_concl[:80]}"
    return sym_len, len(B.steps), concl


def run_guard_verification() -> None:
    print("=== 1. Order-extended Enderton (AX/P1/P2/P3/Q2/MP/GEN + def) Guard Proof Verification ===")
    rng = random.Random(20261221)
    k1_values = [0, 1, 7, 100, 10**6, 10**12]
    total_checked = 0
    for k1 in k1_values:
        b = max(1, k1.bit_length())
        if (1 << b) <= k1:
            b += 1
        test_ks = [1 << b, (1 << b) + 1, (1 << (b + 1)) - 1]
        for j in [0, 1, 2, 5, 10, 20, 50, 100, 250, 500]:
            test_ks.append((1 << (b + j)) + (k1 & ((1 << b) - 1)))
            test_ks.append(((1 << j) * 3) << b)
        for bits in [b + 5, b + 30, b + 100, b + 300]:
            test_ks.append((1 << bits) + rng.randrange(1 << bits))

        max_excess = -10**9
        worst_case = None
        for k in test_ks:
            sym_len, n_steps, _ = build_guard_proof(k, k1)
            lam_k = len(encode_bin(k)) + 1
            excess = sym_len - lam_k
            if excess > max_excess:
                max_excess = excess
                worst_case = (k.bit_length(), sym_len, lam_k, n_steps)
            total_checked += 1
        print(
            f"  k1={k1:<13d} (b={b:<2d}): checked {len(test_ks):2d} closed order-extended proofs | "
            f"max(|pi| - lam(k)) = {max_excess:+6d} "
            f"(bits={worst_case[0]}, |pi|={worst_case[1]}, lam={worst_case[2]}, lines={worst_case[3]})"
        )

    # Full sweep of ALL 501 pure powers k = 2^(7+j), 0 <= j <= 500 (k1 = 100, b = 7),
    # plus extended check up to j = 2000 with every index checked.
    peak_500 = (-10**9, -1, 0, 0, 0)
    peak_2000 = (-10**9, -1, 0, 0, 0)
    sample_rows = {}
    for j in range(0, 2001):
        k = 1 << (7 + j)
        sym_len, n_steps, _ = build_guard_proof(k, 100)
        lam_k = len(encode_bin(k)) + 1
        excess = sym_len - lam_k
        total_checked += 1
        if j <= 500 and excess > peak_500[0]:
            peak_500 = (excess, j, lam_k, sym_len, n_steps)
        if excess > peak_2000[0]:
            peak_2000 = (excess, j, lam_k, sym_len, n_steps)
        if j in (0, 1, 4, 16, 64, 128, 256, 500, 1024, 2000):
            sample_rows[j] = (lam_k, sym_len, excess, n_steps)

    # Also ensure the exact peak j is in sample_rows
    pj = peak_500[1]
    sample_rows[pj] = (peak_500[2], peak_500[3], peak_500[0], peak_500[4])

    print("\n  Full sweep of ALL 501 pure powers k = 2^(7+j), 0 <= j <= 500 (k1 = 100, b = 7):")
    print(f"    Exact max excess over 0 <= j <= 500  : {peak_500[0]:+d} at j = {peak_500[1]} (|pi|={peak_500[3]}, lam={peak_500[2]}, lines={peak_500[4]})")
    print(f"    Max excess over extended j <= 2000   : {peak_2000[0]:+d} at j = {peak_2000[1]} (|pi|={peak_2000[3]}, lam={peak_2000[2]})")
    print(f"  {'j':>5s} | {'lam(k)':>7s} | {'|pi(k)|':>7s} | {'|pi| - lam(k)':>13s} | {'|pi|/lam(k)':>11s} | {'lines':>5s}")
    for j in sorted(sample_rows.keys()):
        lam_k, sym_len, excess, n_steps = sample_rows[j]
        tag = "  <-- peak (0..500)" if j == pj else ""
        print(f"  {j:5d} | {lam_k:7d} | {sym_len:7d} | {excess:+13d} | {sym_len / lam_k:11.4f} | {n_steps:5d}{tag}")
    print(f"  Total closed order-extended guard proofs generated, expanded, and strictly verified: {total_checked}\n")


# =============================================================================
# Part 2: Strict Enderton Hilbert (P1, P2, P3, MP + def) Combinator Verification
# =============================================================================

def measure_enderton_combinators() -> Dict[str, int]:
    print("=== 2. Strict Enderton Hilbert (P1, P2, P3, MP + def) Combinator Verification ===")
    results: Dict[str, int] = {}

    def run_case(name: str, builder_fn, expected_fn) -> int:
        b = EndertonBuilder()
        A = b.define("Ge(x,0)")
        B = b.define("Gt(x,0)")
        C = b.define("Ge(x,E(0))")
        pre_len = b.symbol_length
        builder_fn(b, A, B, C)
        _, concl, total_len = verify_enderton_proof(b.lines, allow_hyp=True)
        exp_concl = expected_fn(b.macros[A], b.macros[B], b.macros[C])
        assert concl == exp_concl, f"{name}: conclusion mismatch"
        delta = total_len - pre_len
        results[name] = delta
        print(f"  {name:<26s}: VERIFIED | lines={len(b.steps):3d} | incremental symbols={delta:5d}")
        return delta

    run_case("axK (P1 weakening)", lambda b, A, B, C: b.p1(A, B), lambda a, b, c: f">({a},>({b},{a}))")
    run_case(
        "mp (modus ponens)",
        lambda b, A, B, C: b.mp(b.hyp(b.imp(A, B)), b.hyp(A), B),
        lambda a, b, c: b,
    )
    run_case(
        "scomb (P2 + 2 MP)",
        lambda b, A, B, C: b.scomb(A, B, C, b.hyp(b.imp(A, b.imp(B, C))), b.hyp(b.imp(A, B))),
        lambda a, b, c: f">({a},{c})",
    )
    run_case(
        "comp (syllogism)",
        lambda b, A, B, C: b.comp(A, B, C, b.hyp(b.imp(A, B)), b.hyp(b.imp(B, C))),
        lambda a, b, c: f">({a},{c})",
    )
    run_case(
        "conjIntro (A->B->A&B)",
        lambda b, A, B, C: b.conj_intro(A, B),
        lambda a, b, c: f">({a},>({b},~(>({a},~({b})))))",
    )
    run_case(
        "conjDiag (A->A&A)",
        lambda b, A, B, C: b.conj_diag(A),
        lambda a, b, c: f">({a},~(>({a},~({a}))))",
    )
    run_case(
        "conjElimL (A&B->A)",
        lambda b, A, B, C: b.conj_elim_l(A, B),
        lambda a, b, c: f">(~(>({a},~({b}))),{a})",
    )
    run_case(
        "conjElimR (A&B->B)",
        lambda b, A, B, C: b.conj_elim_r(A, B),
        lambda a, b, c: f">(~(>({a},~({b}))),{b})",
    )
    run_case(
        "conjComm (A&B->B&A)",
        lambda b, A, B, C: b.conj_comm(A, B),
        lambda a, b, c: f">(~(>({a},~({b}))),~(>({b},~({a}))))",
    )

    b = EndertonBuilder()
    a_tok = b.define("Ge(x,0)")
    c_tok = b.define(b.conj(a_tok, a_tok))
    q_tok = b.define(b.imp("Gt(x,0)", c_tok))
    boxq_tok = b.define("Ge(x,E(0))")
    pre = b.symbol_length
    i_insp = b.hyp(b.imp(boxq_tok, a_tok))
    i_diag = b.conj_diag(a_tok)
    b.comp(boxq_tok, a_tok, c_tok, i_insp, i_diag)
    _, concl, total_len = verify_enderton_proof(b.lines, allow_hyp=True)
    assert concl == f">({b.macros[boxq_tok]},{b.macros[c_tok]})"
    results["joint_premise_overhead"] = total_len - pre
    print(
        f"  {'joint_premise (PB->c)':<26s}: VERIFIED | lines={len(b.steps):3d} | "
        f"incremental symbols={total_len - pre:5d}"
    )

    b2 = EndertonBuilder()
    a2 = b2.define("Ge(x,0)")
    c2 = b2.define(b2.conj(a2, a2))
    bf2 = b2.define("Gt(x,0)")
    pre2 = b2.symbol_length
    b2.p1(c2, bf2)
    _, concl2, total_len2 = verify_enderton_proof(b2.lines, allow_hyp=True)
    assert concl2 == f">({b2.macros[c2]},>({b2.macros[bf2]},{b2.macros[c2]}))"
    results["payor_T0_inc"] = total_len2 - pre2
    print(
        f"  {'payor_T0 (c->(Box_f c->c))':<26s}: VERIFIED | lines={len(b2.steps):3d} | "
        f"incremental symbols={total_len2 - pre2:5d}\n"
    )
    return results



# Literal proof words.  Tags are disjoint from the 256 numeral digits.
# The replay covers the I/W/X fragment, with B, &, >, R and two built-in sources.
DOT = 256
R, AND, IMP, B, PB, FB, I, W, X = range(257, 266)


def num(k):
    return tuple(k.to_bytes(max(1, (k.bit_length()+7)//8), 'big')) + (DOT,)


def target_of(src, n, opp, j):
    mine = (R, src) + num(n) + (opp,) + num(j)
    theirs = (R, opp) + num(j) + (src,) + num(n)
    if src == FB:
        return theirs
    assert src == PB
    c = (AND,) + mine + theirs
    return (IMP, B) + num(n) + c + c


def literal(k):
    a = (R, PB) + num(k) + (PB,) + num(k)
    c = (AND,) + a + a
    return (I,) + num(k) + c + c + (W, B) + num(k) + c + (X,)


def replay(word):
    i = 0

    def pop():
        nonlocal i
        i += 1
        return word[i-1]

    def number():
        first = i
        while word[i] != DOT:
            pop()
        value = int.from_bytes(bytes(word[first:i]), 'big')
        pop()
        assert word[first:i] == num(value)
        return value

    def parse():
        # (exact text, maximum digit count, annotation length, search leaves)
        start = i
        tag = pop()
        if tag == R:
            src, n, opp, j = pop(), number(), pop(), number()
            assert src in (FB, PB) and opp in (FB, PB)
            width = max(len(num(n)), len(num(j))) - 1
            fee = 0
            leaves = [(n, target_of(src, n, opp, j))]
        elif tag in (AND, IMP):
            a, b = parse(), parse()
            width = max(a[1], b[1])
            fee = 14+5*width if tag == AND else max(0, b[2]-a[2])
            leaves = a[3]+b[3] if tag == AND and a[3] and b[3] else []
        else:
            assert tag == B
            n = number()
            a = parse()
            width = max(len(num(n))-1, a[1])
            fee, leaves = a[2], [(n, a[0])]
        return word[start:i], width, fee, leaves

    assert pop() == I
    n = number()
    x, y = parse(), parse()
    code_start = i
    assert pop() == W
    b = parse()
    assert pop() == X
    z = (IMP,) + b[0] + x[0]
    assert y[3] and all(leaf == (n, z) for leaf in y[3])
    assert i-code_start-1 + max(0, x[2]-b[2]) <= x[2]
    length = max(0, y[2]-x[2])
    assert word[i:] == (word[:i]*(length//i+1))[:length]
    return (IMP, B) + num(n) + x[0] + y[0]


def check_literal():
    indices = set(range(1025)) | {256**j+t for j in range(1, 65) for t in (-1,0,1)}
    for k in indices:
        word = literal(k)
        assert replay(word) == target_of(PB, k, PB, k)
        assert len(word) == 39+14*(len(num(k))-1)
        assert (len(word) <= k) == (53 <= k)
    print('Literal file replays:', len(indices), '| lengths at 52, 53, 255, 256:',
          *(len(literal(k)) for k in (52, 53, 255, 256)))


for bad in ("Q2 x ! >(A(x,Gt(E(x),0)),Gt(E(!),0))", "P1 >(!,>(!,!))"):
    try:
        verify_enderton_proof([bad])
    except (AssertionError, ValueError):
        continue
    raise ValueError('Malformed schema accepted')

if __name__ == '__main__':
    check_literal()
    measure_enderton_combinators()
    run_guard_verification()
