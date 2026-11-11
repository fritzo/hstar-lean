#!/usr/bin/env python3
"""Bounded experiments for the ABIND table in doc/a-reduction.md.

Forwarding is tested by finite head witnesses: a different head, an arity
mismatch, or a nested failure to forward a lambda parameter. This is the
structural version of the proposed forwarding obligation. A timeout gives
no verdict. A failed search over the sample pairs gives no universal bound.
"""

import argparse
from dataclasses import dataclass
from itertools import count
from random import Random


@dataclass(frozen=True)
class Term:
    tag: str
    fields: tuple = ()


@dataclass(frozen=True)
class Head:
    lambdas: tuple
    atom: Term
    args: tuple


BOT, TOP, DIV = (Term(tag) for tag in ("bot", "top", "div"))


def var(name):
    return Term("var", (name,))


def lam(name, body):
    return Term("lam", (name, body))


def bind(r, s, body):
    return Term("bind", (r, s, body))


def app(f, *args):
    for arg in args:
        f = Term("app", (f, arg))
    return f


def join(a, b):
    return Term("join", (a, b))


def substitute(t, env):
    if t in env:
        return env[t]
    if t.tag == "lam":
        name, body = t.fields
        return lam(name, substitute(body, {k: v for k, v in env.items() if k != var(name)}))
    if t.tag == "bind":
        r, s, body = t.fields
        return bind(r, s, substitute(body, {k: v for k, v in env.items() if k not in (var(r), var(s))}))
    if t.tag in ("app", "join"):
        return Term(t.tag, tuple(substitute(u, env) for u in t.fields))
    return t


class Machine:
    def __init__(self):
        self.names = count()
        self.exhausted = False

    def heads(self, term, stack, fuel):
        if fuel == 0:
            self.exhausted = True
            return
        rest = fuel - 1
        match term.tag:
            case "app":
                f, x = term.fields
                yield from self.heads(f, (x, *stack), rest)
            case "join":
                for arm in term.fields:
                    yield from self.heads(arm, stack, rest)
            case "lam":
                name, body = term.fields
                if stack:
                    yield from self.heads(substitute(body, {var(name): stack[0]}), stack[1:], rest)
                else:
                    rigid = Term("rigid", (next(self.names),))
                    for h in self.heads(substitute(body, {var(name): rigid}), (), rest):
                        yield Head((rigid, *h.lambdas), h.atom, h.args)
            case "bind":
                r, s, body = term.fields
                name = next(self.names)
                env = {var(r): Term("retract", (name,)), var(s): Term("section", (name,))}
                yield from self.heads(substitute(body, env), stack, rest)
            case "retract" if stack:
                for h in self.heads(stack[0], (), rest):
                    if h.atom != Term("section", term.fields) or len(h.args) != len(h.lambdas) + 1:
                        yield Head((), TOP, ())
                        continue
                    payload, *forward = h.args
                    yield from self.heads(substitute(payload, dict.fromkeys(h.lambdas, TOP)), stack[1:], rest)
                    if self.bad_fields(h.lambdas, forward, rest):
                        yield Head((), TOP, ())
            case "div" if stack:
                if next(self.heads(stack[0], (), rest), None) is not None:
                    yield Head((), TOP, ())
            case "bot":
                pass
            case "top":
                yield Head((), TOP, ())
            case "div" | "retract" | "section" | "rigid":
                yield Head((), term, stack)
            case _:
                raise ValueError(f"unbound variable or unknown constructor: {term}")

    def bad_forward(self, term, target, fuel):
        for h in self.heads(term, (), fuel):
            if h.atom != target or len(h.args) != len(h.lambdas):
                return True
            if self.bad_fields(h.lambdas, h.args, fuel - 1):
                return True
        return False

    def bad_fields(self, binders, fields, fuel):
        for field, target in zip(fields, binders):
            others = {z: TOP for z in binders if z != target}
            if self.bad_forward(substitute(field, others), target, fuel):
                return True
        return False

    def observe(self, term, fuel):
        if next(self.heads(term, (), fuel), None) is not None:
            return "success"
        return "unknown" if self.exhausted else "no head"


I = lam("i", var("i"))
K = lam("k", lam("unused", var("k")))
LOWER = lam("b", app(var("b"), TOP))
DIAGONAL = lam("b", app(var("b"), var("b")))
LEFT_PROBE = lam("b", app(var("b"), K, BOT))
RIGHT_PROBE = lam("b", app(var("b"), app(K, I), BOT))
R, S = var("r"), var("s")
Z = var("z")


def box_pair(width):
    body = app(var(f"a{width}"), var("payload"))
    for i in reversed(range(1, width + 1)):
        body = lam(f"a{i}", body)
    return lam("box", app(var("box"), *([TOP] * (width - 1)), I)), lam("payload", body)


def abstract(names, body):
    for name in reversed(names):
        body = lam(name, body)
    return body


def field_pair(width):
    names = [f"field{i}" for i in range(width)]
    box = var("box")
    payload = var("payload")
    sec = abstract(["payload", *names, "selector"], app(var("selector"), payload, *map(var, names)))
    decode = abstract(["payload", *names], payload)
    tops = [TOP] * width
    retraction = join(app(box, *tops, decode), app(DIV, app(box, *tops, BOT)))
    for i, name in enumerate(names):
        probe_args = tops[:]
        probe_args[i] = BOT
        selector = abstract(["payload", *names], app(DIV, var(name)))
        retraction = join(retraction, app(box, *probe_args, selector))
    return lam("box", retraction), sec


def random_body(rng, depth, variables):
    leaves = (*variables, TOP, BOT, I, K)
    if depth == 0:
        return rng.choice(leaves)
    match rng.randrange(6):
        case 0:
            return rng.choice(leaves)
        case 1:
            z = f"z{depth}"
            return lam(z, random_body(rng, depth - 1, (*variables, var(z))))
        case 2:
            return app(R, random_body(rng, depth - 1, variables))
        case 3:
            return app(S, random_body(rng, depth - 1, variables))
        case 4:
            return join(random_body(rng, depth - 1, variables), random_body(rng, depth - 1, variables))
        case _:
            return app(random_body(rng, depth - 1, variables), random_body(rng, depth - 1, variables))


def balanced_input(rng, depth):
    def arm():
        names = [f"eta{i}" for i in range(rng.randrange(4))]
        rigids = tuple(map(var, names))
        payload = random_body(rng, depth, (R, S, *rigids))
        fields = []
        for rigid in rigids:
            eta = lam("extra", app(rigid, var("extra")))
            fields.append(rng.choice((rigid, BOT, join(rigid, BOT), app(R, app(S, rigid)),
                                      eta, app(R, app(S, eta)))))
        return abstract(names, app(S, payload, *fields))

    term = arm()
    for _ in range(rng.randrange(3)):
        term = join(term, arm())
    return rng.choice((term, app(I, term), app(K, term, BOT)))


def check_balanced(rng, depth, fuel, samples, pairs):
    counted = candidates = timeouts = 0
    retract = Term("retract", (-1,))
    section = Term("section", (-1,))
    for _ in range(samples):
        argument = balanced_input(rng, depth)
        continuation = tuple(rng.choice((BOT, TOP, I, K, app(R, app(S, BOT))))
                             for _ in range(rng.randrange(4)))
        machine = Machine()
        heads = list(machine.heads(substitute(argument, {R: retract, S: section}), (), fuel))
        balanced = bool(heads) and all(
            h.atom == section and len(h.args) == len(h.lambdas) + 1
            and not machine.bad_fields(h.lambdas, h.args[1:], fuel) for h in heads)
        if machine.exhausted:
            timeouts += 1
            continue
        if not balanced:
            continue
        counted += 1
        body = app(R, argument, *continuation)
        generic = Machine().observe(bind("r", "s", body), fuel)
        if generic == "unknown":
            timeouts += 1
        if generic == "no head" and any(
                Machine().observe(substitute(body, {R: r, S: s}), fuel) == "success" for r, s in pairs):
            candidates += 1
            print(f"balanced dominance candidate: {body}")
    print(f"Balanced inputs {counted}/{samples}, dominance candidates {candidates}, timeouts {timeouts}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fuel", type=int, default=80)
    parser.add_argument("--samples", type=int, default=300)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--depth", type=int, default=4)
    parser.add_argument("--balanced-samples", type=int, default=0)
    parser.add_argument("--field-boxes", action="store_true", help="also sample field-storing pairs")
    parser.add_argument("--nonlinear", action="store_true", help="also sample two nonlinear retractions")
    args = parser.parse_args()
    named_cases = {
        "shared cancellation": app(R, app(S, BOT)),
        "forwarded eta": app(R, lam("z", app(S, BOT, Z))),
        "nested cancellation in forwarding": app(R, lam("z", app(S, BOT, app(R, app(S, Z))))),
        "payload rounded at TOP": app(R, lam("z", app(S, app(Z, BOT), Z))),
        "reordered arguments": app(R, lam("z", lam("w", app(S, BOT, var("w"), Z)))),
        "bare section": app(R, S),
        "retraction applied to itself": app(R, R),
        "other section": bind("q", "t", app(R, app(var("t"), BOT))),
        "forged box": app(R, lam("z", app(Z, BOT))),
        "box-family separator": app(R, app(K, app(S, TOP)), BOT),
        "duplicated binder": app(lam("x", app(var("x"), var("x"))), bind("q", "t", var("q"))),
        "argument-headed": lam("z", app(Z, R, S)),
    }
    pairs = [(I, I), (DIV, BOT), (BOT, TOP), (LOWER, K), *(box_pair(k) for k in range(1, 7))]
    if args.field_boxes:
        pairs += [field_pair(k) for k in range(6)]
    if args.nonlinear:
        # Each constant section is killed by self-application.
        pairs += [(DIAGONAL, app(K, LEFT_PROBE)), (DIAGONAL, app(K, RIGHT_PROBE))]
    rng = Random(args.seed)
    dominance = approximation = upper = unknown = 0
    random_cases = ((None, random_body(rng, args.depth, (R, S))) for _ in range(args.samples))
    for name, body in (*named_cases.items(), *random_cases):
        result = Machine().observe(bind("r", "s", body), args.fuel)
        instances = [Machine().observe(substitute(body, {R: r, S: s}), args.fuel) for r, s in pairs]
        ceiling = Machine().observe(substitute(body, {R: DIV, S: TOP}), args.fuel)
        dominance += result == "no head" and "success" in instances
        approximation += result == "success" and "success" not in instances
        upper += result == "success" and ceiling == "no head"
        unknown += result == "unknown"
        if name is not None:
            print(f"{name}: generic {result}, {instances.count('success')}/{len(pairs)} pair witnesses, H1 {ceiling}")
        elif (result == "no head" and "success" in instances) or (result == "success" and "success" not in instances):
            print(f"candidate: {body}")
    print(f"Dominance candidates {dominance}, missing sample witnesses {approximation}, H1 candidates {upper}, generic timeouts {unknown}.")
    if args.balanced_samples:
        check_balanced(rng, args.depth, args.fuel, args.balanced_samples, pairs)


if __name__ == "__main__":
    main()
