"""Bounded, unverified tests of doc/adaptive-masks.md.

Run: python3 Search/adaptive_masks.py --count 80 --depth 4 --size 14
No result from this prototype is a Lean theorem. A budget exit or timeout
is unknown; a detected cycle concerns this particular chosen projection,
not the existence of every mask or the definability of A.
"""

import argparse
import random
import signal
import time
from functools import lru_cache


def V(i):
    return ("v", i)


def L(b):
    return ("l", b)


def A(f, x):
    return ("a", f, x)


def J(x, y):
    return ("j", x, y)


BOT = ("b",)
TOP = ("t",)
IDENTITY = L(V(0))
K = L(L(V(1)))
D = L(A(V(0), V(0)))
P0 = L(L(A(V(1), BOT)))


@lru_cache(None)
def shift(t, d, c=0):
    if t[0] == "v":
        return V(t[1] + d) if t[1] >= c else t
    if t[0] == "l":
        return L(shift(t[1], d, c + 1))
    if t[0] in ("a", "j"):
        return (t[0], shift(t[1], d, c), shift(t[2], d, c))
    return t


@lru_cache(None)
def subst(t, x, k=0):
    if t[0] == "v":
        if t[1] == k:
            return shift(x, k)
        if t[1] > k:
            return V(t[1] - 1)
        return t
    if t[0] == "l":
        return L(subst(t[1], x, k + 1))
    if t[0] in ("a", "j"):
        return (t[0], subst(t[1], x, k), subst(t[2], x, k))
    return t


# arrow(a,b) = lambda f x. b (f (a x))
def arrow(a, b):
    return L(L(A(shift(b, 2), A(V(1), A(shift(a, 2), V(0))))))


class Budget(Exception):
    pass


class Cycle(Exception):
    pass


class Norm:
    def __init__(self):
        self.steps = 0
        self.active = set()
        self.memo = {}

    def nf(self, t):
        if t in self.memo:
            return self.memo[t]
        if t in self.active:
            raise Cycle()
        self.active.add(t)
        f = t
        stack = []
        seen = set()
        while True:
            self.steps += 1
            if self.steps > 12000:
                raise Budget()
            if f[0] == "a":
                stack.append(f[2])
                f = f[1]
                continue
            if f[0] == "l" and stack:
                key = (f, tuple(stack))
                if key in seen:
                    raise Cycle()
                seen.add(key)
                f = subst(f[1], stack.pop())
                continue
            break
        if f[0] in ("b", "t"):
            out = f
        elif f[0] == "j":
            a, b = f[1:]
            for x in reversed(stack):
                a = A(a, x)
                b = A(b, x)
            a = self.nf(a)
            b = self.nf(b)
            out = (
                b
                if a == BOT
                else a
                if b == BOT or a == b
                else TOP
                if a == TOP or b == TOP
                else J(a, b)
            )
        elif f[0] == "l":
            body = self.nf(f[1])
            out = body if body[0] in ("b", "t") else L(body)
        else:
            out = f
            for x in reversed(stack):
                out = A(out, self.nf(x))
        self.active.remove(t)
        self.memo[t] = out
        return out


@lru_cache(None)
def size(t):
    if t[0] == "l":
        return 1 + size(t[1])
    if t[0] in ("a", "j"):
        return 1 + size(t[1]) + size(t[2])
    return 1


D3 = L(A(A(V(0), V(0)), V(0)))
Rbase = L(A(A(V(0), A(V(0), BOT)), A(V(0), BOT)))
SQUARE = L(L(A(V(1), A(V(1), V(0)))))
pairs = [
    ("delta/Kdelta", D, L(D)),
    ("delta/K", D, K),
    ("delta/Kdelta3", D, L(D3)),
    ("base/K(Kdelta)", Rbase, L(L(D))),
    ("square/p0", SQUARE, P0),
]


PB = ("bot",)
PI = ("id",)


def PA(a, b):
    return ("arr", a, b)


@lru_cache(None)
def pc(p, q):
    if p == PB or q == PB:
        return PB
    if p == PI:
        return q
    if q == PI:
        return p
    a, b = p[1:]
    c, d = q[1:]
    return PA(pc(c, a), pc(b, d))


@lru_cache(None)
def code(p):
    if p == PB:
        return BOT
    if p == PI:
        return IDENTITY
    return arrow(code(p[1]), code(p[2]))


@lru_cache(None)
def base(k):
    return PI if k == 0 else PA(PB, base(k - 1))


@lru_cache(None)
def replace(t, x, slot=0):
    if t[0] == "v":
        if t[1] == slot:
            return x
        return V(t[1] - 1) if t[1] > slot else t
    if t[0] == "l":
        return L(replace(t[1], shift(x, 1), slot + 1))
    if t[0] in ("a", "j"):
        return (t[0], replace(t[1], x, slot), replace(t[2], x, slot))
    return t


def rank(p, d):
    if p == PI:
        return True
    if p == PB:
        return False
    return rank(p[2], 0) if d == 0 else rank(p[1], d - 1) and rank(p[2], d - 1)


def apps(f, args):
    for x in args:
        f = A(f, x)
    return f


calls = 0
maxsteps = 0


def normal(t):
    global calls, maxsteps
    calls += 1
    if calls > 30000:
        raise Budget()
    norm = Norm()
    out = norm.nf(t)
    maxsteps = max(maxsteps, norm.steps)
    return out


def head_mask(d, f, args):
    if not args:
        return PI, f
    if d == 0:
        p = base(len(args))
        return p, normal(apps(A(code(p), f), args))
    t = normal(A(shift(f, 1), V(0)))
    a, body = sub_mask(d - 1, t, args[0])
    b, out = head_mask(d - 1, body, args[1:])
    p = PA(a, b)
    result = normal(apps(A(code(p), f), args))
    # Both outputs have equal denotations. Raw eta/constant wrappers may differ.
    return p, result


def sub_mask(d, t, s, slot=0):
    def result(p):
        return p, normal(replace(t, A(code(p), s), slot))

    if t[0] in ("b", "t"):
        return result(PI)
    if t[0] == "l":
        p, _ = sub_mask(d, t[1], shift(s, 1), slot + 1)
        return result(p)
    if t[0] == "j":
        p, _ = sub_mask(d, t[1], s, slot)
        q, _ = sub_mask(d, t[2], normal(A(code(p), s)), slot)
        return result(pc(q, p))
    f = t
    args = []
    while f[0] == "a":
        args.append(f[2])
        f = f[1]
    args.reverse()
    assert f[0] == "v", (t, f)
    p = PI
    for i, a in enumerate(args):
        q, _ = sub_mask(d, a, normal(A(code(p), s)), slot)
        p = pc(q, p)
        # Replay earlier sibling computations at this same refined head.
        for prior in args[:i]:
            normal(replace(prior, A(code(p), s), slot))
    if f[1] == slot:
        n_args = [normal(replace(a, A(code(p), s), slot)) for a in args]
        q, _ = head_mask(d, normal(A(code(p), s)), n_args)
        p = pc(q, p)
    return result(p)


def nf_term(rng, n, budget):
    if budget <= 1:
        return V(rng.randrange(n)) if n and rng.random() < 0.85 else BOT
    choice = rng.random()
    if n == 0 or choice < 0.30:
        return L(nf_term(rng, n + 1, budget - 1))
    if choice < 0.37:
        k = max(1, (budget - 1) // 2)
        return J(nf_term(rng, n, k), nf_term(rng, n, budget - 1 - k))
    head = V(rng.randrange(n))
    left = budget - 1
    while left > 0 and rng.random() < 0.80:
        used = rng.randint(1, left)
        head = A(head, nf_term(rng, n, used))
        left -= used
    return head


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--count", type=int, default=35)
    parser.add_argument("--depth", type=int, default=3)
    parser.add_argument("--size", type=int, default=11)
    parser.add_argument("--open-terms", action="store_true")
    parser.add_argument("--case-seconds", type=float, default=1.0)
    parser.add_argument("--seconds", type=float, default=45.0)
    opt = parser.parse_args()
    rng = random.Random(30106334)
    stress = list(pairs)
    delta = D
    stress.append(
        ("depth-two-loop", L(A(V(0), L(delta))), L(L(apps(V(0), [BOT, delta, delta]))))
    )
    tests = stress + [
        (
            f"random-{i}",
            nf_term(rng, 0, rng.randint(3, opt.size)),
            nf_term(rng, 0, rng.randint(3, opt.size)),
        )
        for i in range(opt.count)
    ]
    tests = [(name, r, s, None) for name, r, s in tests]
    if opt.open_terms:
        tests += [
            (
                f"open-{i}",
                nf_term(rng, 2, rng.randint(3, opt.size)),
                nf_term(rng, 1, rng.randint(3, opt.size)),
                rng.randrange(2),
            )
            for i in range(opt.count)
        ]
    start = time.monotonic()
    successes = unknown = 0
    for d in range(opt.depth + 1):
        for name, r, s, slot in tests:
            if time.monotonic() - start >= opt.seconds:
                print(
                    "TOTAL TIME BUDGET",
                    f"successes={successes}",
                    f"unknown={unknown}",
                    flush=True,
                )
                return
            signal.setitimer(signal.ITIMER_REAL, opt.case_seconds)
            global calls, maxsteps
            calls = 0
            maxsteps = 0
            t0 = time.monotonic()
            try:
                if slot is None:
                    rhead = normal(A(shift(r, 1), V(0)))
                    shead = normal(A(shift(s, 1), V(0)))
                    p, out = sub_mask(d, rhead, shead)
                else:
                    p, out = sub_mask(d, r, s, slot)
                assert rank(p, d), (d, p)
                # Replay the original interposed composite, not only its normalized source.
                if slot is None:
                    normal(A(shift(r, 1), A(code(p), A(shift(s, 1), V(0)))))
                else:
                    normal(replace(r, A(code(p), s), slot))
                successes += 1
                print(
                    d,
                    name,
                    "OK",
                    f"calls={calls}",
                    f"maxsteps={maxsteps}",
                    f"out={size(out)}",
                    f"seconds={time.monotonic() - t0:.3f}",
                    flush=True,
                )
            except (Budget, RecursionError, TimeoutError) as e:
                unknown += 1
                print(d, name, "BUDGET", type(e).__name__, f"calls={calls}", flush=True)
            except Cycle:
                print(d, name, "CYCLE", repr(r), repr(s), flush=True)
                raise
            finally:
                signal.setitimer(signal.ITIMER_REAL, 0)
                shift.cache_clear()
                subst.cache_clear()
                size.cache_clear()
                code.cache_clear()
                pc.cache_clear()
                replace.cache_clear()
    print("COMPLETE", f"successes={successes}", f"unknown={unknown}", flush=True)


if __name__ == "__main__":
    signal.signal(signal.SIGALRM, lambda *_: (_ for _ in ()).throw(TimeoutError()))
    main()
