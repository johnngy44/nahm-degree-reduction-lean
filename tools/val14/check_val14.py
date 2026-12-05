"""Independent check of the algebraic identities used in NahmDR/Val14.lean.

The script reads the Lean file as text, parses the definitions (`def ... : C7 := ...`), the
coefficient equations of `Pt`, the facts `hD2`, `hD3` of `Facts`, the statements of the
identity lemmas and the `linear_combination` certificates, and checks with sympy that

    goal.lhs - goal.rhs - (certificate.lhs - certificate.rhs) == 0

as polynomials. As in Lean's `ring`, `ρ₀₁⁻¹` is treated as an independent variable `u`
(the only relation used is the hypothesis `ρ₀₁ * ρ₀₁⁻¹ = 1`, passed explicitly).

Usage:  python3 check_val14.py path/to/Val14.lean
"""
import re
import sys

import sympy as sp

SRC = open(sys.argv[1], encoding="utf-8").read()

# ---------------------------------------------------------------- tokenizer / parser
TOK = re.compile(r"\s*(?:(\d+)|([A-Za-z_Ͱ-Ͽ][A-Za-z0-9_.'Ͱ-Ͽ]*)|(⁻¹)|(.))")
GREEK = {"ρ": "rho", "α": "alpha"}


def sym_name(s):
    for g, n in GREEK.items():
        s = s.replace(g, n)
    return s


class Parser:
    def __init__(self, text, env):
        self.toks = []
        pos = 0
        text = text.strip()
        while pos < len(text):
            m = TOK.match(text, pos)
            if m is None or m.end() == pos:
                raise ValueError("tokenize error at " + text[pos:pos + 20])
            pos = m.end()
            if m.group(1):
                self.toks.append(("num", int(m.group(1))))
            elif m.group(2):
                self.toks.append(("id", m.group(2)))
            elif m.group(3):
                self.toks.append(("inv", None))
            elif m.group(4) and m.group(4).strip():
                self.toks.append(("op", m.group(4)))
        self.i = 0
        self.env = env

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else (None, None)

    def take(self):
        t = self.toks[self.i]
        self.i += 1
        return t

    def expect(self, op):
        t = self.take()
        assert t == ("op", op), (t, op)

    def parse(self):
        e = self.sum()
        assert self.i == len(self.toks), self.toks[self.i:]
        return e

    def sum(self):
        e = self.prod()
        while self.peek() in (("op", "+"), ("op", "-")):
            op = self.take()[1]
            f = self.prod()
            e = e + f if op == "+" else e - f
        return e

    def prod(self):
        e = self.unary()
        while self.peek() in (("op", "*"), ("op", "/")):
            op = self.take()[1]
            f = self.unary()
            e = e * f if op == "*" else e / f
        return e

    def unary(self):
        if self.peek() == ("op", "-"):
            self.take()
            return -self.unary()
        return self.power()

    def power(self):
        b = self.postfix()
        if self.peek() == ("op", "^"):
            self.take()
            ex = self.unary()
            return b ** ex
        return b

    def postfix(self):
        e, raw = self.app()
        while self.peek()[0] == "inv":
            self.take()
            if raw == "J.ρ01":
                e = sp.Symbol("u")
            else:
                e = e ** -1
            raw = None
        return e

    def is_atom_start(self):
        k, v = self.peek()
        return k in ("num", "id") or (k, v) == ("op", "(")

    def atom(self):
        k, v = self.take()
        if k == "num":
            return sp.Integer(v), None
        if k == "id":
            return ("ID", v), v
        if (k, v) == ("op", "("):
            e = self.sum()
            self.expect(")")
            return e, None
        raise ValueError((k, v))

    def value(self, a):
        if isinstance(a, tuple) and a and a[0] == "ID":
            return self.env.ident(a[1])
        return a

    def app(self):
        head, raw = self.atom()
        args = []
        while self.is_atom_start():
            args.append(self.atom()[0])
        if not args:
            return self.value(head), raw
        assert isinstance(head, tuple) and head[0] == "ID", head
        fname = head[1]
        assert args[0] == ("ID", "J"), (fname, args)
        vals = [self.value(a) for a in args[1:]]
        return self.env.call(fname, vals), None


class Env:
    def __init__(self):
        self.defs = {}      # name -> (params, body expr)
        self.jets = {}      # H2 etc -> expr
        self.subst = {}     # identifier -> expr (for certificate names)

    def ident(self, name):
        if name in self.subst:
            return self.subst[name]
        if name.startswith("J."):
            f = name[2:]
            if f in self.jets:
                return self.jets[f]
            return sp.Symbol(sym_name(f))
        return sp.Symbol(sym_name(name))

    def call(self, fname, vals):
        params, body = self.defs[fname]
        assert len(params) == len(vals), (fname, params, vals)
        return body.subs({sp.Symbol(p): v for p, v in zip(params, vals)}, simultaneous=True)


ENV = Env()


def P(text):
    return Parser(text, ENV).parse()


# ---------------------------------------------------------------- definitions
for m in re.finditer(r"^def (H2|H3|K2|T3|V2) : C7 := (.*)$", SRC, re.M):
    ENV.jets[m.group(1)] = P(m.group(2))

for m in re.finditer(r"^def (\w+) \(J : Jets\) \(([^)]*) : C7\) : C7 :=(.*?)(?=\n\n)", SRC, re.S | re.M):
    name, params, body = m.group(1), m.group(2).split(), m.group(3)
    ENV.defs[name] = (params, P(body))

print("definitions:", sorted(ENV.defs), "jets:", sorted(ENV.jets))


def eq_parts(stmt):
    """Split `lhs = rhs` at the top-level `=`."""
    depth = 0
    for i, c in enumerate(stmt):
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
        elif c == "=" and depth == 0 and stmt[i - 1] not in "<>!:" and stmt[i + 1] != ">":
            return stmt[:i], stmt[i + 1:]
    raise ValueError(stmt)


def diff(stmt):
    l, r = eq_parts(stmt)
    return sp.expand(P(l) - P(r))


def field(struct, name):
    m = re.search(r"^structure " + struct + r" .*?$(.*?)(?=\n\n)", SRC, re.S | re.M)
    body = m.group(1)
    m2 = re.search(r"^  " + name + r" : (.*?)(?=\n  \w+ :|\Z)", body, re.S | re.M)
    return " ".join(m2.group(1).split())


E1 = diff(field("Pt", "E1"))
E2 = diff(field("Pt", "E2"))
E3 = diff(field("Pt", "E3"))
hD2 = diff(field("Facts", "hD2"))
hD3 = diff(field("Facts", "hD3"))


def theorem_stmt(name):
    m = re.search(r"^theorem " + name + r"\b(.*?):= by", SRC, re.S | re.M)
    s = m.group(1)
    # drop binders `(F : Facts J) (P : Pt ...)` and leading ':'
    s = re.sub(r"\((F|P) : [^)]*\)", "", s)
    s = s.strip()
    assert s.startswith(":"), s[:40]
    return " ".join(s[1:].split())


def check(label, expr):
    ok = sp.expand(expr) == 0
    print(("OK   " if ok else "FAIL ") + label)
    if not ok:
        print("   residue:", sp.factor(sp.expand(expr)))
    return ok


results = []
u = sp.Symbol("u")
rho01 = sp.Symbol("rho01")

# identities proved by `ring`
for name in ["E2_split", "E2_int", "E3_int"]:
    results.append(check(name, diff(theorem_stmt(name))))

# `key_eq`, `refine_eq`
key = diff(theorem_stmt("key_eq"))
results.append(check("key_eq", key - (E1 - P("t ^ 2") * hD2)))
ref = diff(theorem_stmt("refine_eq"))
results.append(check("refine_eq", ref - (E1 - P("t ^ 2") * hD2 - P("t ^ 3") * hD3)))

# `E3_decomp`: linear_combination e - (k01 u) hf + (k01 δ) hu
goal = diff(theorem_stmt("E3_decomp"))
m = re.search(r"theorem E3_decomp.*?linear_combination (.*?)\n", SRC, re.S)
cert = m.group(1)
ENV.subst = {"e": E3, "hf": ref, "hu": rho01 * u - 1}
results.append(check("E3_decomp", goal - P(cert)))
ENV.subst = {}

# `E3_main.hkey`: linear_combination (r D2²) hd + cv ez
m = re.search(r"have hkey : (.*?) := by\n\s*linear_combination (.*?)\n", SRC, re.S)
hk_goal = diff(" ".join(m.group(1).split()))
ENV.subst = {"hd": goal, "ez": P("zeta J r t") - P("r * J.D2 ^ 2 * t ^ 3")}
results.append(check("E3_main.hkey", hk_goal - P(m.group(2))))
ENV.subst = {}

# `pole_half.hsum`, `pole_deep.hsum`: linear_combination e
for thm, name, E in [("pole_half", "hsum", E3), ("pole_deep", "hsum", E2), ("pole_deep", "hsum3", E3)]:
    m = re.search(r"theorem " + thm + r".*?have " + name + r" : (.*?) := by", SRC, re.S)
    results.append(check(thm + "." + name, diff(" ".join(m.group(1).split())) - E))

# `E2_main.hE`: from E2_split, t² Q + R₂ = 0
m = re.search(r"have hE : (t \^ 2 \* Qv.*?) := by", SRC, re.S)
results.append(check("E2_main.hE", diff(" ".join(m.group(1).split())) - E2))

# `eps_lt.e`
m = re.search(r"have e : (eps J r t D = .*?) := by", SRC, re.S)
results.append(check("eps_lt.e", diff(" ".join(m.group(1).split()))))

# `integral`: the rearrangements of E₂ and E₃ and the final identity
E2i = diff(theorem_stmt("E2_int").split(" = ", 1)[1] + " = 0")
E3i = diff(theorem_stmt("E3_int").split(" = ", 1)[1] + " = 0")
results.append(check("E2_int rhs = E2", E2i - E2))
results.append(check("E3_int rhs = E3", E3i - E3))
blk = SRC[SRC.index("theorem integral"):]
for m in re.finditer(r"have (\w+) : (J\.(?:H2|j00|k00) .*? = .*?) := by\n\s*linear_combination (hE2|hE3)", blk, re.S):
    E = E2 if m.group(3) == "hE2" else E3
    results.append(check("integral." + m.group(1) + " (" + m.group(3) + ")", diff(" ".join(m.group(2).split())) - E))
m = re.search(r"have e : (J\.j00 \* J\.T3 - J\.k00 \* J\.H3 =.*?) := by ring", blk, re.S)
results.append(check("integral.e", diff(" ".join(m.group(1).split()))))

print("all identities verified" if all(results) else "SOME IDENTITY FAILED")
sys.exit(0 if all(results) else 1)
