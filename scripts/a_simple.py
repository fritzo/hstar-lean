#!/usr/bin/env python3
"""Bounded experiments comparing small recursive A candidates with ABIND.

The reference is the generic-pair head machine in generic_pair_search.py.
A candidate term is executed by Pomagma's affine reducer, imported from a
sibling checkout of pomagma-private (set POMAGMA_CHECKOUT to override).

Verdicts are bounded: a convergence within fuel is a real convergence, but
a failure to converge within fuel proves nothing. See doc/a-simple.md.

Usage, with the Python environment of pomagma-private:
    ../pomagma-private/.venv/bin/python scripts/a_simple.py \
        --samples 500 --balanced-samples 500 --forwarding-samples 1500
Run it from a scratch directory: Pomagma writes pomagma.log to the cwd.
"""

import argparse
import os
import sys
from random import Random

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import generic_pair_search as gps  # noqa: E402

POMAGMA_CHECKOUT = os.environ.get(
    "POMAGMA_CHECKOUT",
    os.path.join(os.path.dirname(__file__), "..", "..", "pomagma-private"),
)
sys.path.insert(0, os.path.abspath(POMAGMA_CHECKOUT))
from pomagma.reducer import affine  # noqa: E402

################################################################################
# Named lambda syntax, compiled to de Bruijn affine terms.


class Lam:
    """Named lambda-join syntax: var, lam, app, join, and constants."""

    __slots__ = ("tag", "fields")

    def __init__(self, tag, *fields):
        self.tag = tag
        self.fields = fields

    def __call__(self, *args):
        result = self
        for arg in args:
            result = Lam("app", result, arg)
        return result

    def __or__(self, other):
        return Lam("join", self, other)

    def __repr__(self):
        return f"{self.tag}{self.fields}"


BOT, TOP, DIV, SEMI = Lam("BOT"), Lam("TOP"), Lam("DIV"), Lam("SEMI")
_fresh = iter(range(10**12))


def lam(fun, nargs=None):
    """Higher-order abstract syntax: lam(lambda x, y: body)."""
    if nargs is None:
        nargs = fun.__code__.co_argcount
    names = [Lam("var", f"_{next(_fresh)}") for _ in range(nargs)]
    body = fun(*names)
    for name in reversed(names):
        body = Lam("lam", name.fields[0], body)
    return body


def compile_term(term, env=()):
    """Compile named syntax to a closed affine term."""
    match term.tag:
        case "BOT":
            return affine.BOT
        case "TOP":
            return affine.TOP
        case "DIV":
            return affine.DIV
        case "SEMI":
            return affine.SEMI
        case "var":
            return affine.VAR(env.index(term.fields[0]))
        case "lam":
            name, body = term.fields
            return affine.ABS(compile_term(body, (name, *env)))
        case "app":
            fun, arg = term.fields
            return affine.APP(compile_term(fun, env), compile_term(arg, env))
        case "join":
            lhs, rhs = term.fields
            return affine.JOIN(compile_term(lhs, env), compile_term(rhs, env))
    raise ValueError(f"unknown tag: {term.tag}")


def from_generic(term, env=None, ctor=None):
    """Translate generic_pair_search syntax to Lam syntax.

    A nested binder `bind r s M` becomes `ctor (lambda r s. M)`.
    """
    env = env or {}
    match term.tag:
        case "bot":
            return BOT
        case "top":
            return TOP
        case "div":
            return DIV
        case "var":
            return env[term.fields[0]]
        case "lam":
            name, body = term.fields
            return lam(lambda x: from_generic(body, {**env, name: x}, ctor))
        case "app":
            fun, arg = term.fields
            return from_generic(fun, env, ctor)(from_generic(arg, env, ctor))
        case "join":
            lhs, rhs = term.fields
            return from_generic(lhs, env, ctor) | from_generic(rhs, env, ctor)
        case "bind" if ctor is not None:
            r, s, body = term.fields
            return ctor(lam(lambda x, y: from_generic(body, {**env, r: x, s: y}, ctor)))
    raise ValueError(f"unsupported tag: {term.tag}")


################################################################################
# Basic combinators.

I = lam(lambda x: x)  # noqa: E741
K = lam(lambda x, y: x)
KI = lam(lambda x, y: y)
Y = lam(lambda f: lam(lambda x: f(x(x)))(lam(lambda x: f(x(x)))))


def pair(x, y):
    return lam(lambda k: k(x, y))


def fst(p):
    return p(K)


def snd(p):
    return p(KI)


################################################################################
# Candidates for A, each the least fixed point of an operator on a.


def phi_nested(a, base="identity", test="pair"):
    """Widen a pair by one field, stored in a nested Church pair.

    The widened section is s+ x y = s <x, y>. The widened retraction
    decodes the payload with TOP in the new field, and joins a test that
    the new field forwards a fresh marker:

        r+ u = fst (r (u TOP)) | a (lambda r' s'. r' (snd (r (u (s' BOT)))))

    Ablations: base is "identity" for <I, I>, "raise" for the type-raising
    pair with an arity test, or "raise-no-arity". test is "pair" as above,
    "semi" to use Pomagma's SEMI atom, "inside" to apply r' inside the
    selector, r (u (s' BOT)) (K r'), or "none".
    """
    bases = {
        "identity": pair(I, I),
        "raise": pair(lam(lambda u: u(I) | DIV(u(BOT))), lam(lambda x, k: k(x))),
        "raise-no-arity": pair(lam(lambda u: u(I)), lam(lambda x, k: k(x))),
    }

    def widen(r, s):
        def field(u):
            return lam(lambda y: snd(r(u(y))))

        tests = {
            "pair": lambda u: a(lam(lambda r1, s1: r1(field(u)(s1(BOT))))),
            "semi": lambda u: SEMI(field(u), BOT),
            "inside": lambda u: a(lam(lambda r1, s1: r(u(s1(BOT)), K(r1)))),
            "none": lambda u: BOT,
        }
        retract = lam(lambda u: fst(r(u(TOP))) | tests[test](u))
        section = lam(lambda x, y: s(pair(x, y)))
        return pair(retract, section)

    return bases[base] | a(lam(widen))


def phi_marked(a, marker="self", decoder=True, base="identity"):
    """Widen with a marker pair instead of a fresh draw for every check.

    marker "self" uses the pair being widened as its own marker, so the
    operator calls a only once and A is the join of one chain of pairs:

        r+ u = r (u TOP) K | r (u (s BOT)) (K r)

    marker "fresh" draws the marker from a. With decoder=False the decoder
    and the check merge into one call with the marker in the new field:

        r+ u = a (lambda r' s'. r (u (s' BOT)) (lambda p y. p | r' y))

    With decoder="bot", the decoder puts BOT in the new field instead of TOP.
    """
    bases = {
        "identity": pair(I, I),
        "raise-no-arity": pair(lam(lambda u: u(I)), lam(lambda x, k: k(x))),
    }

    def widen(r, s):
        def checked(u, r1, s1):
            if decoder:
                return r(u(s1(BOT)), K(r1))
            return r(u(s1(BOT)), lam(lambda p, y: p | r1(y)))

        def check(u):
            if marker == "self":
                return checked(u, r, s)
            return a(lam(lambda r1, s1: checked(u, r1, s1)))

        def retract(u):
            if not decoder:
                return check(u)
            return r(u(BOT if decoder == "bot" else TOP), K) | check(u)

        return pair(lam(retract), lam(lambda x, y: s(pair(x, y))))

    return bases[base] | a(lam(widen))


def phi_flat(a, max_width=4):
    """The paper's operator, truncated to widths 0 ... max_width.

    P_n x y1 ... yn k = k x y1 ... yn, decoded with TOP fields, an arity
    test, and one forwarding test per field.
    """
    result = BOT
    for n in range(max_width + 1):

        def section(n=n):
            return lam(lambda *xs: lam(lambda k: k(*xs)), n + 1)

        def retract(n=n):
            tops = [TOP] * n
            decoder = lam(lambda x, *ys: x, n + 1)

            def body(u):
                term = u(*tops, decoder) | DIV(u(*tops, BOT))
                for i in range(n):
                    term = term | a(lam(_field_test(u, n, i)))
                return term

            return lam(body)

        result = result | pair(retract(), section())
    return result


def _field_test(u, n, i):
    """Callback for a pair (r1, s1) testing that field i forwards s1 BOT."""

    def test(r1, s1):
        args = [TOP] * n
        args[i] = s1(BOT)
        return u(*args, lam(lambda x, *ys: r1(ys[i]), n + 1))

    return test


CANDIDATES = {
    "simple": lambda: Y(lam(lambda a: phi_nested(a))),
    "flat": lambda: Y(lam(lambda a: phi_flat(a))),
    "raise": lambda: Y(lam(lambda a: phi_nested(a, base="raise"))),
    "raise-no-arity": lambda: Y(lam(lambda a: phi_nested(a, base="raise-no-arity"))),
    "raise-inside": lambda: Y(lam(lambda a: phi_nested(a, base="raise", test="inside"))),
    "inside": lambda: Y(lam(lambda a: phi_nested(a, test="inside"))),
    "semi-test": lambda: Y(lam(lambda a: phi_nested(a, test="semi"))),
    "no-forwarding": lambda: Y(lam(lambda a: phi_nested(a, test="none"))),
    "self": lambda: Y(lam(lambda a: phi_marked(a))),
    "self-merged": lambda: Y(lam(lambda a: phi_marked(a, decoder=False))),
    "self-merged-raise": lambda: Y(
        lam(lambda a: phi_marked(a, decoder=False, base="raise-no-arity"))
    ),
    "merged": lambda: Y(lam(lambda a: phi_marked(a, marker="fresh", decoder=False))),
    "bot-decoder": lambda: Y(lam(lambda a: phi_marked(a, marker="fresh", decoder="bot"))),
}

################################################################################
# Experiments.


def show(term):
    """Compact rendering of generic_pair_search syntax."""
    match term.tag:
        case "var":
            return term.fields[0]
        case "lam":
            name, body = term.fields
            return f"(\\{name}. {show(body)})"
        case "app":
            fun, arg = term.fields
            return f"({show(fun)} {show(arg)})"
        case "join":
            return "(" + " | ".join(map(show, term.fields)) + ")"
        case "bind":
            r, s_, body = term.fields
            return f"(A {r} {s_}. {show(body)})"
    return term.tag.upper()


def generic_verdict(body, fuel):
    """Reference verdict for A (lambda r s. body)."""
    return gps.Machine().observe(gps.bind("r", "s", body), fuel)


def candidate_converges(a, body, fuel, max_complexity):
    callback = from_generic(gps.abstract(["r", "s"], body), ctor=a)
    term = compile_term(a(callback))
    return term.converges(fuel, max_complexity)


EASY_PAIRS = [
    (gps.I, gps.I),
    (gps.DIV, gps.BOT),
    (gps.BOT, gps.TOP),
    (gps.LOWER, gps.K),
    *(gps.box_pair(k) for k in range(1, 7)),
    *(gps.field_pair(k) for k in range(6)),
]


def easy_witness(body, fuel):
    """Whether a simple fixed pair already makes the body converge."""
    for r, s in EASY_PAIRS:
        instance = gps.substitute(body, {gps.R: r, gps.S: s})
        if gps.Machine().observe(instance, fuel) == "success":
            return True
    return False


def compare(a, bodies, fuel, gfuel, max_complexity, verbose=False):
    """Tally agreement between a candidate and the generic machine.

    A success is hard when no pair in EASY_PAIRS witnesses it; those pairs
    include field-storing sections with non-recursive forwarding tests.
    """
    counts = dict(agree=0, success=0, hard=0, unsound=0, missing=0, missing_hard=0, unknown=0)
    for name, body in bodies:
        generic = generic_verdict(body, gfuel)
        if generic == "unknown":
            counts["unknown"] += 1
            continue
        ours = candidate_converges(a, body, fuel, max_complexity)
        hard = generic == "success" and not easy_witness(body, gfuel)
        counts["success"] += generic == "success"
        counts["hard"] += hard
        if ours and generic == "no head":
            counts["unsound"] += 1
            print(f"UNSOUND? {name}: {show(body)}")
        elif not ours and generic == "success":
            counts["missing"] += 1
            counts["missing_hard"] += hard
            if verbose:
                print(f"missing within fuel ({'hard' if hard else 'easy'}): {name}: {show(body)}")
        else:
            counts["agree"] += 1
        if verbose and name is not None:
            print(f"{name}: generic {generic}, candidate {ours}, hard {hard}")
    return counts


def balanced_bodies(rng, depth, samples):
    """Retraction applied to random section-headed inputs and continuations."""
    for _ in range(samples):
        argument = gps.balanced_input(rng, depth)
        continuation = tuple(
            rng.choice((gps.BOT, gps.TOP, gps.I, gps.K, gps.app(gps.R, gps.app(gps.S, gps.BOT))))
            for _ in range(rng.randrange(4))
        )
        yield None, gps.app(gps.R, argument, *continuation)


def near_forwarder(rng, z, others, depth):
    """A random term that may or may not forward the variable z.

    Forwarding means being below z in every admissible instance; defects
    may be nested under eta-expansions, so detecting them needs recursion.
    """
    choices = ["z", "bot", "top", "other", "eta", "join", "cancel", "section", "swap"]
    if depth == 0:
        choices = choices[:4]
    match rng.choice(choices):
        case "z":
            return z
        case "bot":
            return gps.BOT
        case "top":
            return gps.TOP
        case "other":
            return rng.choice(others) if others else z
        case "eta":
            e = gps.var(f"e{depth}")
            return gps.lam(e.fields[0], gps.app(z, near_forwarder(rng, e, (), depth - 1)))
        case "join":
            return gps.join(z, near_forwarder(rng, z, others, depth - 1))
        case "cancel":
            return gps.app(gps.R, gps.app(gps.S, near_forwarder(rng, z, others, depth - 1)))
        case "section":
            e = gps.var(f"e{depth}")
            return gps.lam(e.fields[0], gps.app(z, gps.app(gps.S, e)))
        case "swap":
            e, f = gps.var(f"e{depth}"), gps.var(f"f{depth}")
            fields = [
                near_forwarder(rng, e, (f,), depth - 1),
                near_forwarder(rng, f, (e,), depth - 1),
            ]
            return gps.abstract([e.fields[0], f.fields[0]], gps.app(z, *rng.sample(fields, 2)))


def forwarding_bodies(rng, depth, samples, max_width=3):
    """r (lambda z1 ... zn. s P F1 ... Fm) BOT BOT.

    With P = BOT this converges iff some field fails to forward, or m
    differs from n. The BOT arguments separate TOP from other responses.
    """
    for _ in range(samples):
        n = rng.randrange(max_width + 1)
        m = n if rng.random() < 0.8 else rng.randrange(max_width + 1)
        zs = [gps.var(f"z{i}") for i in range(n)]
        fields = []
        for i in range(m):
            z = zs[i] if i < n else gps.TOP
            others = tuple(zs[:i] + zs[i + 1 :])
            fields.append(near_forwarder(rng, z, others, depth))
        payload = rng.choice((gps.BOT, gps.BOT, gps.I, *zs))
        operand = gps.abstract([z.fields[0] for z in zs], gps.app(gps.S, payload, *fields))
        yield None, gps.app(gps.R, operand, gps.BOT, gps.BOT)


NAMED_CASES = {
    "shared cancellation": gps.app(gps.R, gps.app(gps.S, gps.BOT)),
    "cancellation then TOP": gps.app(gps.R, gps.app(gps.S, gps.TOP)),
    "forwarded eta": gps.app(gps.R, gps.lam("z", gps.app(gps.S, gps.BOT, gps.Z))),
    "payload rounded at TOP": gps.app(
        gps.R, gps.lam("z", gps.app(gps.S, gps.app(gps.Z, gps.BOT), gps.Z))
    ),
    "reordered arguments": gps.app(
        gps.R, gps.lam("z", gps.lam("w", gps.app(gps.S, gps.BOT, gps.var("w"), gps.Z)))
    ),
    "bare section": gps.app(gps.R, gps.S),
    "retraction applied to itself": gps.app(gps.R, gps.R),
    "forged box": gps.app(gps.R, gps.lam("z", gps.app(gps.Z, gps.BOT))),
    "box-family separator": gps.app(gps.R, gps.app(gps.K, gps.app(gps.S, gps.TOP)), gps.BOT),
    "dropped field": gps.app(gps.R, gps.lam("z", gps.app(gps.S, gps.BOT, gps.BOT))),
    "argument-headed": gps.lam("z", gps.app(gps.Z, gps.R, gps.S)),
}


def nested_bodies(rng, depth, samples, max_width=2):
    """Bodies with an inner binder `bind q t`, mixing both pairs.

    Each sample is r' (lambda z1 ... zn. s' P F1 ... Fm) BOT BOT inside or
    outside the inner binder, where r' and s' are drawn independently from
    the outer and inner pairs. A retraction applied to another binder's
    section must give TOP, which needs a width order between the pairs.
    """
    q, t = gps.var("q"), gps.var("t")
    for _ in range(samples):
        retract = rng.choice((gps.R, q))
        section = rng.choice((gps.S, t))
        n = rng.randrange(max_width + 1)
        m = n if rng.random() < 0.8 else rng.randrange(max_width + 1)
        zs = [gps.var(f"z{i}") for i in range(n)]
        fields = []
        for i in range(m):
            z = zs[i] if i < n else gps.TOP
            fields.append(near_forwarder(rng, z, tuple(zs[:i] + zs[i + 1 :]), depth))
        payload = rng.choice((gps.BOT, gps.BOT, gps.I, *zs))
        operand = gps.abstract([z.fields[0] for z in zs], gps.app(section, payload, *fields))
        body = gps.app(retract, operand, gps.BOT, gps.BOT)
        if rng.random() < 0.5:
            # A second, independent use of the other pair before the observation.
            other = rng.choice((gps.app(q, gps.app(t, gps.I)), gps.app(gps.R, gps.app(gps.S, gps.I))))
            body = gps.app(other, body)
        yield None, gps.bind("q", "t", body)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", choices=sorted(CANDIDATES), default="simple")
    parser.add_argument("--fuel", type=int, default=30000)
    parser.add_argument("--generic-fuel", type=int, default=80)
    parser.add_argument("--max-complexity", type=float, default=1e7)
    parser.add_argument("--samples", type=int, default=100)
    parser.add_argument("--depth", type=int, default=4)
    parser.add_argument("--balanced-samples", type=int, default=0)
    parser.add_argument("--forwarding-samples", type=int, default=0)
    parser.add_argument("--nested-samples", type=int, default=0)
    parser.add_argument("--seed", type=int, default=0)
    args = parser.parse_args()

    a_term = CANDIDATES[args.candidate]()
    rng = Random(args.seed)
    bodies = [*NAMED_CASES.items()]
    bodies += [
        (None, gps.random_body(rng, args.depth, (gps.R, gps.S))) for _ in range(args.samples)
    ]
    bodies += balanced_bodies(rng, args.depth, args.balanced_samples)
    bodies += forwarding_bodies(rng, args.depth, args.forwarding_samples)
    bodies += nested_bodies(rng, args.depth, args.nested_samples)
    counts = compare(
        a_term, bodies, args.fuel, args.generic_fuel, args.max_complexity, verbose=True
    )
    print(counts)


if __name__ == "__main__":
    main()
