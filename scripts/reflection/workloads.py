"""Deterministic enumerators and held-out goal families.

The engine only receives subterms. No goal edges or proof labels are input.
"""

from itertools import product

import calculus as c
from calculus import (
    S,
    K,
    J,
    app,
    atoms,
    binary,
    const,
    dot,
    entry,
    eq,
    join,
    neg,
    pull,
    push,
    zero,
    truth,
    data,
    read,
    box,
    fork,
    stage,
    short,
    done,
)


def literal():
    """All application trees over three atoms in order of leaf count."""
    levels = [[], [S, K, J]]
    yield from levels[1]
    for n in range(2, 100):
        level = []
        for i in range(1, n):
            for f, x in product(levels[i], levels[n - i]):
                y = app(f, x)
                level.append(y)
                yield y
        levels.append(level)


def support(m, n):
    lo, hi = sorted((m, n))
    for j in range(hi + 1):
        yield stage(j)
        if j % 2 == hi % 2:
            yield c.same(j)
        if j < hi and lo < hi:
            yield c.rise(j)
        if j >= lo:
            yield push(stage(lo), stage(j))
            yield c.pad(lo, j)
    yield push(stage(m), stage(n))
    yield push(stage(hi), c.merge(m, n))


def literals_with_keys():
    """An alternative enumeration, using the same size order for program bodies."""
    for t in literal():
        yield t
        yield entry((stage(0), t))
        yield entry(zero(t))


def rank_terms():
    for m, n in product(range(10), repeat=2):
        yield from support(m, n)


def atoms_of_data():
    a, b = atoms["hd"], atoms["tl"]
    i, z, s = atoms["I"], const(atoms["seed"]), atoms["next"]
    return [a, b, i, z, dot(s, a), dot(s, z), dot(s, dot(s, z)), dot(a, b)]


def insertions():
    x = atoms["seed"]
    y = fork(x, x)
    return [x, y, fork(y, x), fork(x, y)]


def arith_ops():
    z = const(atoms["seed"])
    for x in atoms_of_data():
        yield x
        for op in (atoms["add"], atoms["mul"]):
            yield binary(op, x, z)
            yield binary(op, x, dot(atoms["next"], z))


def set_ops():
    for x in insertions():
        yield box(x)
        yield read(x)
        for y in insertions():
            yield read(fork(x, y))


def logic_ops():
    yield from (
        atoms["bot"],
        atoms["prev"],
        atoms["I"],
        atoms["scan"],
        atoms["div"],
        atoms["add"],
        atoms["mul"],
        atoms["hd"],
        atoms["tl"],
    )


def samples():
    """An interleaved stream of arithmetic, set and general operators."""
    pools = list(map(lambda f: list(f()), (logic_ops, arith_ops, set_ops)))
    seen = set()
    for j in range(max(map(len, pools))):
        for pool in pools:
            if j < len(pool) and pool[j] not in seen:
                yield pool[j]
                seen.add(pool[j])


def arithmetic():
    i, s, z = atoms["I"], atoms["next"], const(atoms["seed"])
    step = dot(K, s)
    for x in atoms_of_data():
        for f, b in [(i, step), (z, atoms["add"])]:
            op = app(atoms["fold"], f, b)
            yield dot(f, x)
            for y in (z, x):
                v = binary(op, x, y)
                yield v
                yield binary(op, x, dot(s, y))
                yield binary(b, v, x)
                for rhs in (x, z, dot(f, x), dot(s, v), binary(b, v, x)):
                    yield entry(eq(v, rhs))
        yield entry(pull(data(), x))
        yield entry(pull(data(), dot(s, x)))
        yield entry(pull(pull(data(), s), x))
        yield dot(dot(atoms["data"], s), x)
        yield entry(eq(x, x))
    d = data()
    for _ in range(8):
        yield entry(d)
        d = pull(d, s)


def sets():
    for x, y, z in product(insertions(), repeat=3):
        t = fork(x, fork(y, z))
        yield t
        yield read(t)
        yield join(box(x), read(fork(y, z)))
        yield join(box(y), read(z))
        yield join(box(x), read(z))
        yield join(box(x), box(y))
        yield entry(eq(read(t), read(fork(y, fork(x, z)))))
        yield entry(eq(read(t), read(fork(x, z))))
        yield entry(zero(read(t)))
        yield join(box(x), dot(atoms["div"], read(t)))
        yield join(read(fork(y, z)), dot(atoms["div"], read(t)))
        yield entry(zero(read(fork(y, z))))
        yield entry(zero(box(x)))
        yield entry(zero(read(x)))
        yield entry(eq(read(x), read(x)))


def operators():
    b = c.Builder()
    div = atoms["div"]
    for f in samples():
        test = dot(div, f)
        for g in (f, test):
            yield entry(zero(g))
            yield entry(short(g))
            yield entry(b.long_step(g))
            yield join(atoms["bot"], g)
            yield join(g, dot(div, g))
            yield join(f, dot(div, g))
            yield join(g, test)
        yield entry(c.request(f))
        yield entry(c.family(f))
        yield entry(pull(zero(f), atoms["tl"]))
        yield entry(eq(f, f))


def contexts():
    b = c.Builder()
    for f in samples():
        q = c.nonzero(atoms["hd"], dot(f, atoms["tl"]))
        for v in (b.agree(q), b.tight(q)):
            yield entry(v)
            yield entry(pull(v, c.pack()))
        yield entry(q)
        for p in (zero(f), q, c.family(f)):
            yield entry(neg(p))
            yield entry(neg(neg(p)))
            yield entry(b.meet(data(), p))
            yield entry(b.bound(p))
            yield entry(pull(p, atoms["tl"]))
        yield entry(pull(eq(f, f), atoms["tl"]))
        yield entry(eq(dot(f, atoms["tl"]), dot(f, atoms["tl"])))


def mixed():
    """Enumerate pairs of operations with increasing sum of their sample indices."""
    b = c.Builder()
    ops = list(samples())
    for n in range(2 * len(ops)):
        for i, f in enumerate(ops):
            if not 0 <= n - i < len(ops):
                continue
            g = ops[n - i]
            j = join(f, g)
            yield entry(zero(j))
            yield entry(zero(dot(f, g)))
            yield entry(eq(f, g))
            yield entry(b.meet(zero(f), zero(g)))
            yield entry(b.meet(neg(zero(f)), zero(g)))
            yield join(f, dot(atoms["div"], j))
            yield join(f, j)
            yield entry(short(j))
            yield entry(c.request(j))
            yield entry(pull(zero(f), g))
            yield entry(pull(zero(j), g))
    yield from literal()


def workload():
    """Give all variants the same programs, including the rank support."""
    b = c.Builder()
    a, t = atoms["hd"], atoms["tl"]
    env = b.meet(pull(data(), a), pull(truth(), t))
    for p in (truth(), c.falsehood(), data(), env, b.long_goal(), done()):
        yield entry(p)
    yield from rank_terms()
    pools = [arithmetic(), sets(), operators(), contexts()]
    while pools:
        for pool in pools.copy():
            try:
                yield next(pool)
            except StopIteration:
                pools.remove(pool)
    yield from mixed()


def goals():
    """Each triple is a family and a desired sequent. No proof is seeded."""
    b = c.Builder()
    a, t = atoms["hd"], atoms["tl"]
    env = b.meet(pull(data(), a), pull(truth(), t))
    z = const(atoms["seed"])
    s = atoms["next"]
    for x in atoms_of_data():
        yield "add-zero", env, eq(binary(atoms["add"], x, z), x)
        yield "mul-zero", env, eq(binary(atoms["mul"], x, z), z)
        yield "data-step", pull(data(), x), pull(data(), dot(s, x))
    for x, y in product(insertions(), repeat=2):
        u = read(fork(x, y))
        yield "duplicate", truth(), eq(read(fork(x, fork(x, y))), u)
        yield "member", zero(u), zero(box(x))
        yield "subset", zero(u), zero(read(y))
    for f in arith_ops():
        yield "arith-zeros", zero(f), zero(dot(atoms["div"], f))
        yield "arith-zeros", zero(dot(atoms["div"], f)), zero(f)
    yield "total", short(atoms["prev"]), done()
    yield "total", short(atoms["bot"]), done()
    yield "total", b.long_step(atoms["prev"]), b.long_goal()
    yield "total", b.long_step(atoms["bot"]), b.long_goal()
    for f in samples():
        q = c.nonzero(a, dot(f, t))
        yield "agreement", b.tight(q), b.agree(q)
        yield "stability", neg(neg(q)), q
        yield "projection", b.meet(data(), q), q


def tests():
    b = c.Builder()
    a, t = atoms["hd"], atoms["tl"]
    for f in samples():
        q = c.nonzero(a, dot(f, t))
        yield "complement", c.request(f)
        yield "collection", b.agree(q)
        yield "tight", b.tight(q)


def probe_goals():
    for family, test in tests():
        yield family, truth(), neg(c.reject(test))


def probes():
    """Support for proving that a witness exists, including the fresh probe."""
    b = c.Builder()
    a, t = atoms["hd"], atoms["tl"]
    yield entry(truth())
    yield entry(c.falsehood())
    yield from rank_terms()
    u = pull(truth(), t)
    for v in (truth(), c.falsehood()):
        yield entry(pull(v, t))
    left = const(atoms["bot"])
    yield dot(atoms["pair"], dot(left, t))
    for right in (left, const(atoms["top"])):
        yield app(S, dot(dot(atoms["pair"], left), t), dot(right, t))
    for _, test in tests():
        r = c.reject(test)
        query = neg(r)
        demand = (r[0], app(S, dot(query[1], t), a))
        yield entry(test)
        yield entry(pull(test, c.pack()))
        yield entry(r)
        yield entry(query)
        yield entry(pull(query, t))
        yield entry(pull(r, t))
        yield dot(K, dot(r[1], t))
        yield entry(demand)
        yield entry(b.meet(u, demand))
    yield from workload()
