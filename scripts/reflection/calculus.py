"""Ground term builders and open Horn patterns for Board.

A nonnegative integer denotes a closed term in the shared syntax graph.
A string denotes a rule variable. A tuple denotes an open application.
The same constructors build patterns and test inputs.
"""

from functools import cache

S, K, J = range(3)
nodes = [None, None, None]
index = {}


def app(f, *args):
    for x in args:
        if isinstance(f, int) and isinstance(x, int):
            p = (f, x)
            if p not in index:
                index[p] = len(nodes)
                nodes.append(p)
            f = index[p]
        else:
            f = (f, x)
    return f


def load(path):
    with open(path) as file:
        for line in file:
            name, x = line.split()
            if name.isdecimal():
                if app(int(name), int(x)) != len(nodes) - 1:
                    raise ValueError("expected a shared application graph")
            else:
                atoms[name] = int(x)
    check_exports()


atoms = {}


def dot(f, x):
    return app(atoms["B"], f, x)


def const(x):
    return app(K, x)


def push(x, y):
    return app(S, dot(atoms["pair"], x), y)


def binary(f, x, y):
    return app(S, dot(f, x), y)


def join(x, y):
    return app(J, x, y)


def entry(p):
    return push(*p)


def eq(x, y):
    return atoms["I"], push(x, y)


def truth():
    c = const(atoms["bot"])
    return eq(c, c)


def falsehood():
    return eq(const(atoms["bot"]), const(atoms["top"]))


def data():
    return atoms["I"], atoms["data"]


def neg(p):
    n, x = p
    return const(n), dot(K, x)


def pull(p, t):
    n, x = p
    return n, dot(x, t)


def reject(p):
    n, x = p
    return const(n), app(atoms["unc"], x)


def zeros(x, p):
    return eq(app(S, p, x), const(atoms["bot"]))


def zero(f):
    return eq(f, atoms["bot"])


def nonzero(x, p):
    return eq(dot(atoms["div"], app(S, p, x)), const(atoms["top"]))


def pack():
    return push(atoms["hd"], atoms["tl"])


def lift(f):
    a, b = atoms["hd"], atoms["tl"]
    x = app(S, dot(a, a), dot(a, b))
    y = app(S, dot(b, a), dot(b, b))
    c = atoms["curry"]
    return app(c, app(c, binary(f, x, y)))


def arrange(x, y, f):
    return app(atoms["curry"], binary(f, dot(x, atoms["hd"]), dot(y, atoms["tl"])))


@cache
def stage(n):
    return atoms["I"] if n == 0 else const(stage(n - 1))


@cache
def same(n):
    return (
        atoms["zero"] if n == 0 else atoms["one"] if n == 1 else lift(lift(same(n - 2)))
    )


@cache
def rise(n):
    return atoms["base"] if n == 0 else app(atoms["B"], rise(n - 1))


@cache
def pad(m, n):
    return atoms["I"] if m == n else dot(rise(n - 1), pad(m, n - 1))


@cache
def merge(m, n):
    k = max(m, n)
    return arrange(pad(m, k), pad(n, k), same(k))


def short(f):
    g = atoms["guard"]
    t = dot(g, dot(app(atoms["B"], atoms["div"]), f))
    return eq(join(g, t), t)


def done():
    return zero(atoms["orbit"])


def request(f):
    w = atoms["hd"]
    p = dot(f, atoms["tl"])
    d, g = atoms["div"], atoms["guard"]
    bad = dot(d, dot(atoms["orbit"], binary(S, w, dot(app(atoms["B"], d), p))))
    test = dot(g, dot(app(atoms["B"], d), join(w, p)))
    return eq(join(bad, test), const(app(g, atoms["top"])))


def family(f):
    return zeros(atoms["hd"], dot(f, atoms["tl"]))


def fork(x, y):
    return app(dot(app(atoms["B"], K), atoms["pair"]), x, y)


class Builder:
    """Inline the premises of Board.Entry. Ground use records all required blends."""

    def __init__(self):
        self.needs = []
        self.support = set()
        self.ranks = {stage(i): i for i in range(48)}

    def meet(self, p, q):
        m, x = p
        n, y = q
        if m in self.ranks and n in self.ranks:
            i, j = self.ranks[m], self.ranks[n]
            self.support.add((i, j))
            return stage(max(i, j)), binary(merge(i, j), x, y)
        k, f = f"r{len(self.needs)}", f"op{len(self.needs)}"
        self.needs.append(("blend", push(m, n), push(k, f)))
        return k, binary(f, x, y)

    def arrow(self, p, q):
        return neg(self.meet(p, neg(q)))

    def bound(self, q):
        return reject(neg(self.arrow(pull(data(), atoms["hd"]), q)))

    def agree(self, q):
        a, b = atoms["hd"], atoms["tl"]
        u = family(a)
        v = pull(q, push(a, dot(b, b)))
        return self.bound(self.meet(self.arrow(u, v), self.arrow(v, u)))

    def tight(self, q):
        a, b = atoms["hd"], atoms["tl"]
        m, body = q
        n = const(m)
        if isinstance(m, int) and isinstance(body, int):
            i = self.ranks[m]
            self.support.update(((0, i), (i + 1, i + 1)))
            f, g, k = rise(i), merge(0, i), merge(i + 1, i + 1)
        else:
            f, g, k = "riseOp", "testOp", "excludeOp"
            self.needs.extend(
                [
                    ("rise", m, f),
                    ("blend", push(stage(0), m), push(m, g)),
                    ("blend", push(n, n), push(n, k)),
                ]
            )
        x, y, e, w = dot(a, a), dot(b, a), dot(b, b), dot(a, b)
        live = binary(merge(0, 0), pull(data(), a)[1], nonzero(a, w)[1])
        dead = binary(merge(0, 0), pull(data(), x)[1], zeros(x, w)[1])
        u = dot(body, push(a, e))
        v = app(S, dot(f, dot(body, push(x, e))), y)
        r = atoms["unc"]
        return n, binary(k, app(r, binary(g, live, u)), app(r, binary(g, dead, v)))

    def long_step(self, f):
        return self.bound(self.arrow(family(f), family(atoms["I"])))

    def long_goal(self):
        return self.bound(family(atoms["I"]))


def check_exports():
    c = Builder()
    i, a, b = atoms["I"], atoms["hd"], atoms["tl"]
    q = nonzero(a, b)
    checks = dict(
        unit=entry(truth()),
        fail=entry(falsehood()),
        empty=app(atoms["inl"], i),
        node=fork(i, K),
        long=entry(c.long_step(atoms["prev"])),
        goal=entry(c.long_goal()),
        short=entry(short(atoms["prev"])),
        done=entry(done()),
        check=entry(request(i)),
        agree=entry(c.agree(q)),
        tight=entry(c.tight(q)),
        add=entry(eq(binary(atoms["add"], a, const(atoms["seed"])), a)),
        env=entry(c.meet(pull(data(), a), pull(truth(), b))),
        merge=merge(2, 5),
        pad=pad(2, 5),
        same=same(5),
    )
    for name, x in checks.items():
        if atoms["ref_" + name] != x:
            raise ValueError(f"Lean output differs for {name}")


def equations(extras=True):
    """Pairs of open terms. Both sides must be present before a merge."""
    i, bot = atoms["I"], atoms["bot"]
    a, b = atoms["hd"], atoms["tl"]
    x, y, z, f, g = "x", "y", "z", "f", "g"
    unc, step, seed = atoms["unc"], atoms["next"], const(atoms["seed"])
    fold = app(atoms["fold"], f, g)
    out = {
        "left": (dot(i, x), x),
        "right": (dot(x, i), x),
        "assoc": (dot(dot(x, y), z), dot(x, dot(y, z))),
        "distribute": (dot(app(S, x, y), z), app(S, dot(x, z), dot(y, z))),
        "constant": (dot(const(x), y), const(x)),
        "fst": (dot(a, push(x, y)), x),
        "snd": (dot(b, push(x, y)), y),
        "drop": (app(S, dot(K, x), y), x),
        "zero": (app(bot, x), bot),
        "zeroComp": (dot(bot, x), bot),
        "under": (dot(app(unc, x), y), app(unc, dot(x, push(a, dot(y, b))))),
        "beta": (app(S, dot(app(unc, x), b), a), dot(x, pack())),
        "tagSeed": (dot(atoms["tag"], seed), const(bot)),
        "tagNext": (dot(atoms["tag"], step), const(atoms["top"])),
        "cancel": (dot(atoms["cancel"], step), i),
        "previous": (app(S, dot(atoms["prev"], b), dot(step, a)), app(S, dot(i, b), a)),
        "seed": (binary(fold, x, seed), dot(f, x)),
        "next": (binary(fold, x, dot(step, y)), binary(g, binary(fold, x, y), x)),
    }
    if extras:
        top, div, scan = atoms["top"], atoms["div"], atoms["scan"]
        out.update(
            idempotent=(join(x, x), x),
            commute=(join(x, y), join(y, x)),
            least=(join(bot, x), x),
            greatest=(join(x, top), top),
            absorb=(join(x, join(x, y)), join(x, y)),
            divBound=(join(x, dot(div, x)), dot(div, x)),
            divIdem=(dot(div, dot(div, x)), dot(div, x)),
            component=(join(x, dot(div, join(x, y))), dot(div, join(x, y))),
            other=(join(y, dot(div, join(x, y))), dot(div, join(x, y))),
            readEmpty=(read(app(atoms["inl"], x)), bot),
            readAdd=(read(fork(x, y)), join(box(x), read(y))),
            scanEmpty=(app(scan, f, app(atoms["inl"], x)), bot),
            scanAdd=(app(scan, f, fork(x, y)), join(app(f, x), app(scan, f, y))),
        )
    return out


def aux_rules():
    m, n, f, g = "m", "n", "f", "g"
    i = atoms["I"]
    yield "origin", ("level", i)
    yield "mark", ("level", const(m)), ("level", m)
    yield "base", ("rise", i, atoms["base"])
    yield "advance", ("rise", const(m), app(atoms["B"], f)), ("rise", m, f)
    yield "pad0", ("pad", push(m, m), i), ("level", m)
    yield (
        "pad1",
        ("pad", push(m, const(n)), dot(g, f)),
        ("pad", push(m, n), f),
        ("rise", n, g),
    )
    yield "even", ("same", i, atoms["zero"])
    yield "odd", ("same", const(i), atoms["one"])
    yield "lift", ("same", const(const(m)), lift(lift(f))), ("same", m, f)
    yield (
        "up",
        ("blend", push(m, n), push(n, arrange(g, i, f))),
        ("pad", push(m, n), g),
        ("same", n, f),
    )
    yield (
        "down",
        ("blend", push(m, n), push(m, arrange(i, g, f))),
        ("pad", push(n, m), g),
        ("same", m, f),
    )


def infer(p, q):
    return ("infer", entry(p), entry(q))


def rules(version, fixed=False):
    """The Horn heads come first. Equality premises match existing applications."""
    yield from aux_rules()
    i, a, b, div = atoms["I"], atoms["hd"], atoms["tl"], atoms["div"]
    m, n, level, x, y, z, f, g = "m", "n", "l", "x", "y", "z", "f", "g"
    p, q, t = (m, x), (n, y), (level, z)
    gp, gq, gt = ("level", m), ("level", n), ("level", level)
    yield "refl", infer(p, p), gp
    yield "trans", ("infer", x, z), ("infer", x, y), ("infer", y, z)
    yield "pull", infer(pull(p, f), pull(q, f)), gp, gq, infer(p, q)
    c = Builder()
    r = c.meet(p, q)
    yield "left", infer(r, p), gp, gq, *c.needs
    yield "right", infer(r, q), gp, gq, *c.needs
    c = Builder()
    yield "pair", infer(p, c.meet(q, t)), gp, gq, gt, *c.needs, infer(p, q), infer(p, t)
    c = Builder()
    failure = infer(c.meet(pull(p, b), (n, app(S, dot(y, b), a))), falsehood())
    positive = infer(p, (const(n), y))
    yield "intro", positive, gp, gq, *c.needs, failure
    yield "elim", failure, gp, gq, *c.needs, positive
    yield "equation", infer(neg(neg((i, x))), (i, x))
    yield "identity", infer(p, eq(y, y)), gp
    c = Builder()
    u, v = dot(a, a), dot(b, a)
    lhs = c.meet(eq(u, v), pull(p, push(v, b)))
    yield "replace", infer(lhs, pull(p, push(u, b))), gp, *c.needs
    seed = const(atoms["seed"])
    step = atoms["next"]
    yield "seed", infer(truth(), pull(data(), seed))
    yield "next", infer(data(), pull(data(), step))
    c = Builder()
    ext = c.meet(pull(data(), a), pull(p, b))
    conclusion = infer(p, c.bound(q))
    yield (
        "cases",
        conclusion,
        gp,
        gq,
        *c.needs,
        infer(p, pull(q, push(seed, i))),
        infer(ext, pull(q, push(dot(step, a), b))),
    )
    c = Builder()
    check = c.tight(q) if version == 28 else c.agree(q)
    if fixed and version == 27:
        yield "affirm", infer(reject(check), falsehood()), gq, *c.needs
    else:
        yield (
            "collect",
            infer(truth(), p),
            gp,
            gq,
            *c.needs,
            infer(pull(check, pack()), pull(p, b)),
        )
    if version == 28:
        yield "reveal", infer(check, c.agree(q)), gq, *c.needs
    c = Builder()
    if version in (27, 28):
        yield "total", infer(c.long_step(atoms["prev"]), c.long_goal())
    else:
        yield "lower", infer(c.long_step(f), short(f))
        yield "raise", infer(done(), c.long_goal())
        yield "baseTotal", infer(short(atoms["prev"]), done())
        yield "weaken", infer(short(f), short(g)), ("equal", join(f, g), g)
        rhs = dot(div, f)
        yield "zeros", infer(zero(f), zero(g)), ("equal", join(g, rhs), rhs)
        if version == 32:
            if fixed:
                yield "affirmMask", infer(reject(request(f)), falsehood())
            else:
                yield "discard", infer(truth(), p), gp, infer(request(f), pull(p, b))


def read(t):
    return app(atoms["C"], atoms["scan"], t)


def box(x):
    return app(atoms["C"], atoms["I"], x)
