"""Finite existing-term saturation, with congruence closure before Horn inference.

Every application in both the head and body is a lookup. No inference
allocates programs. All rules are positive, including the equality tests.
"""

from collections import Counter, defaultdict
from functools import cache

import calculus as c


class Relation:
    def __init__(self, arity):
        self.all = set()
        self.index = [defaultdict(list) for _ in range(arity)]
        self.apply = {} if arity == 3 else None

    def add(self, row):
        if row in self.all:
            return False
        self.all.add(row)
        for col, value in enumerate(row):
            self.index[col][value].append(row)
        if self.apply is not None:
            self.apply[row[:2]] = row
        return True

    def lookup(self, cols):
        if self.apply is not None and cols[0] is not None and cols[1] is not None:
            row = self.apply.get(cols[:2])
            if row is None or (cols[2] is not None and cols[2] != row[2]):
                return ()
            return (row,)
        if None not in cols:
            return (cols,) if cols in self.all else ()
        found = self.all
        for i, k in enumerate(cols):
            if k is not None:
                option = self.index[i].get(k, ())
                if len(option) < len(found):
                    found = option
        return found


class Missing(Exception):
    pass


class Matcher:
    """A conjunctive query over existing unary, binary, and application facts."""

    def __init__(self, graph, head, body):
        self.atoms = []
        self.graph = graph
        self.compiled = {}
        self.aliases = {}
        try:
            self.output = tuple(map(self.term, head))
            for name, *args in body:
                values = tuple(map(self.term, args))
                if name == "equal":
                    a, b = values
                    if isinstance(a, int) and isinstance(b, int):
                        if a != b:
                            raise Missing
                    elif isinstance(a, str):
                        self.aliases[a] = b
                    else:
                        self.aliases[b] = a
                else:
                    self.atoms.append((name, values))
            if self.aliases:

                def rewrite(row):
                    return tuple(self.aliases.get(v, v) for v in row)

                self.output = rewrite(self.output)
                self.atoms = [(r, rewrite(a)) for r, a in self.atoms]
            self.atoms = list(dict.fromkeys(self.atoms))
        except Missing:
            self.output = None

    def term(self, x):
        if isinstance(x, str):
            return x
        if isinstance(x, int):
            v = self.graph.resolve(x)
            if v is None:
                raise Missing
            return v
        if x not in self.compiled:
            f, a = map(self.term, x)
            y = "$" + str(len(self.compiled))
            self.compiled[x] = y
            self.atoms.append(("app", (f, a, y)))
        return self.compiled[x]

    def results(self, db):
        if self.output is None:
            return
        tasks = [(db[k], args) for k, args in self.atoms]
        env = {}

        def solve(todo):
            if not todo:
                yield tuple(env[k] if isinstance(k, str) else k for k in self.output)
                return
            best = None
            for i, (rel, args) in enumerate(todo):
                values = tuple(env.get(k) if isinstance(k, str) else k for k in args)
                candidates = rel.lookup(values)
                size = len(candidates)
                if not size:
                    return
                if best is None or size < best[0]:
                    best = (size, i, candidates)
                    if size == 1:
                        break
            _, i, candidates = best
            args = todo[i][1]
            rest = todo[:i] + todo[i + 1 :]
            for row in candidates:
                added = []
                for k, v in zip(args, row):
                    if isinstance(k, str):
                        if k not in env:
                            env[k] = v
                            added.append(k)
                        elif env[k] != v:
                            break
                    elif k != v:
                        break
                else:
                    yield from solve(rest)
                for k in added:
                    del env[k]

        yield from solve(tasks)


def subterms(terms):
    have = set()
    stack = list(terms)
    while stack:
        t = stack.pop()
        if t in have:
            continue
        have.add(t)
        if t >= 3:
            stack.extend(c.nodes[t])
    return have


class Graph:
    def __init__(self, terms, equations):
        self.domain = sorted(subterms(terms))
        self.parent = {t: t for t in self.domain}
        self.merges = Counter()
        self.resolve = cache(self._resolve)
        while True:
            self.rebuild()
            self.resolve.cache_clear()
            changed = False
            # Match against an immutable round, then close congruence again.
            for name, (lhs, rhs) in equations.items():
                query = Matcher(self, (lhs, rhs), ())
                for x, y in query.results({"app": self.app}):
                    if self.union(x, y):
                        self.merges[name] += 1
                        changed = True
            if not changed:
                break
        self.size = sum(k == v for k, v in self.parent.items())

    def find(self, t):
        while self.parent[t] != t:
            self.parent[t] = self.parent[self.parent[t]]
            t = self.parent[t]
        return t

    def union(self, x, y):
        a, b = self.find(x), self.find(y)
        if a == b:
            return False
        self.parent[max(a, b)] = min(a, b)
        return True

    def rebuild(self):
        while True:
            table = {}
            changed = False
            for t in self.domain:
                if t < 3:
                    continue
                left, r = c.nodes[t]
                pair = self.find(left), self.find(r)
                value = self.find(t)
                if self.union(table.setdefault(pair, value), value):
                    self.merges["congruence"] += 1
                    changed = True
            if not changed:
                break
        self.app = Relation(3)
        for (left, r), v in table.items():
            self.app.add((left, r, v))

    def _resolve(self, t):
        if t < 3:
            return self.find(t) if t in self.parent else None
        left, r = c.nodes[t]
        row = self.app.apply.get((self.resolve(left), self.resolve(r)))
        return None if row is None else row[2]


class Run:
    def __init__(self, graph, version, zero_only=False, fixed=False, schemes=None):
        self.graph = graph
        self.db = {
            r: Relation(1 if r == "level" else 2)
            for r in ("level", "rise", "pad", "same", "blend", "infer", "align")
        }
        self.db["app"] = graph.app
        self.fired = Counter()
        self.gains = Counter()
        self.rounds = []
        aux, rules = [], []
        for name, (dest, *head), *pre in (
            c.rules(version, fixed) if schemes is None else schemes
        ):
            if name == "trans":
                continue
            if zero_only and name not in (
                "origin",
                "refl",
                "pull",
                "identity",
                "seed",
                "next",
                "baseTotal",
                "weaken",
                "zeros",
                "discard",
            ):
                continue
            item = name, dest, Matcher(graph, head, pre)
            (rules if dest == "infer" else aux).append(item)
        self.close(aux, False)
        self.close(rules, True)

    def close(self, program, transitive):
        count = 0
        while True:
            count += 1
            gains = 0
            for name, dest, query in program:
                out = self.db[dest]
                found = set(query.results(self.db))
                self.fired[name] = len(found)
                new = found.difference(out.all)
                for row in new:
                    out.add(row)
                self.gains[name] += len(new)
                gains += len(new)
            if transitive:
                increased = self.transitive()
                self.gains["trans"] += increased
                gains += increased
            if gains == 0:
                break
        self.rounds.append(count)

    def transitive(self):
        edges = self.db["infer"]
        adj = defaultdict(set)
        for x, y in edges.all:
            adj[x].add(y)
        added = 0
        for x in list(adj):
            seen = adj[x].copy()
            stack = list(seen)
            while stack:
                for y in adj.get(stack.pop(), ()):
                    if y not in seen:
                        stack.append(y)
                        seen.add(y)
            for y in seen - adj[x]:
                edges.add((x, y))
                added += 1
        return added

    def status(self, p, q):
        x, y = map(self.graph.resolve, (c.entry(p), c.entry(q)))
        if x is None or y is None:
            return "absent"
        if (x, y) in self.db["infer"].all:
            return "proved" if x != y else "merged"
        return "unknown"


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask -= low


class Packed:
    """Ground only existing keys. Maintain a reflexive transitive relation in bit rows.

    No fact enters the graph from a proof. The eleven level rules can therefore
    be saturated before inference. The two projections, pullback and pairing
    have special joins to avoid materializing products of unrelated keys.
    """

    def __init__(self, graph, version, zero_only=False, fixed=False):
        self.graph = graph
        self.db = {
            r: Relation(1 if r == "level" else 2)
            for r in ("level", "rise", "pad", "same", "blend")
        }
        self.db["app"] = graph.app
        self.gains = Counter()
        self.fired = Counter()
        self.rounds = []
        aux = []
        rules = []
        for name, (dest, *head), *pre in c.rules(version, fixed):
            if zero_only and name not in (
                "origin",
                "refl",
                "trans",
                "pull",
                "identity",
                "seed",
                "next",
                "baseTotal",
                "weaken",
                "zeros",
                "discard",
            ):
                continue
            if dest == "infer":
                rules.append((name, head, pre))
            else:
                aux.append((name, dest, Matcher(graph, head, pre)))
        Run.close(self, aux, False)

        def select(out, *deps):
            return set(Matcher(graph, out, deps).results(self.db))

        p = ("m", "x")
        level = ("level", "m")
        self.ids = {k: j for j, (k,) in enumerate(sorted(select([c.entry(p)], level)))}
        n = len(self.ids)
        diagonal = [1 << j for j in range(n)]
        self.out = diagonal.copy()
        self.inc = diagonal.copy()
        self.identities = 0
        for (k,) in select([c.entry(c.eq("x", "x"))]):
            if k in self.ids:
                self.identities |= 1 << self.ids[k]
        for j in range(n):
            self.out[j] |= self.identities
        for j in bits(self.identities):
            self.inc[j] = (1 << n) - 1

        self.pulls = []
        pulls = defaultdict(dict)
        for f, k, h in sorted(
            select(["f", c.entry(p), c.entry(c.pull(p, "f"))], level)
        ):
            pulls[f][self.ids[k]] = self.ids[h]
        for table in pulls.values():
            self.pulls.append((table, sum(1 << i for i in table)))

        self.pairs = []
        if not zero_only:
            b = c.Builder()
            q = ("n", "y")
            v = b.meet(p, q)
            self.pairs = sorted(
                tuple(self.ids[t] for t in row)
                for row in select(
                    [c.entry(p), c.entry(q), c.entry(v)],
                    level,
                    ("level", "n"),
                    *b.needs,
                )
            )
        self.clauses = {}
        self.footprints = {}
        for name, head, pre in rules:
            if name in ("refl", "trans", "pair", "pull", "identity"):
                continue
            fields = list(head)
            deps = []
            for atom in pre:
                if atom[0] == "infer":
                    fields.extend(atom[1:])
                else:
                    deps.append(atom)
            # An unrecognized key can occur in a premise but never obtain
            # a fact, by the readback invariant. Keep only usable instances.
            instances = []
            for row in sorted(select(fields, *deps)):
                if all(t in self.ids for t in row):
                    instances.append(tuple(self.ids[t] for t in row))
            self.clauses[name] = instances
            self.footprints[name] = len(instances)
        self.gains["refl"] = n
        self.gains["identity"] = max(0, n - 1) * self.identities.bit_count()
        self.saturate()

    def add(self, i, j):
        if self.out[i] & (1 << j):
            return 0
        # In a preorder every new path has the form x -> i -> j -> y.
        left, right = self.inc[i], self.out[j]
        gains = 0
        for x in bits(left):
            gains += (right & ~self.out[x]).bit_count()
            self.out[x] |= right
        for y in bits(right):
            self.inc[y] |= left
        return gains

    def saturate(self):
        count = 0
        while True:
            count += 1
            total = 0
            for name, instances in self.clauses.items():
                hits = 0
                for row in instances:
                    if all(
                        self.out[row[i]] & (1 << row[i + 1])
                        for i in range(2, len(row), 2)
                    ):
                        hits += 1
                        gain = self.add(row[0], row[1])
                        total += gain
                        self.gains[name] += gain
                self.fired[name] = hits
            for i, j, v in self.pairs:
                for u in bits(self.inc[i] & self.inc[j] & ~self.inc[v]):
                    gain = self.add(u, v)
                    total += gain
                    self.gains["pair"] += gain
            for table, mask in self.pulls:
                for src, dst in table.items():
                    for j in bits(self.out[src] & mask):
                        gain = self.add(dst, table[j])
                        total += gain
                        self.gains["pull"] += gain
            if total == 0:
                break
        self.rounds.append(count)
        self.size = sum(row.bit_count() for row in self.out)
        self.nondiagonal = sum(
            (row & ~self.identities & ~(1 << i)).bit_count()
            for i, row in enumerate(self.out)
        )

    def edges(self):
        keys = list(self.ids)
        for x, row in enumerate(self.out):
            for y in bits(row):
                yield keys[x], keys[y]

    def status(self, p, q):
        x, y = map(self.graph.resolve, (c.entry(p), c.entry(q)))
        if x is None or y is None:
            return "absent"
        if (
            x in self.ids
            and y in self.ids
            and self.out[self.ids[x]] & (1 << self.ids[y])
        ):
            return "proved" if x != y else "merged"
        return "unknown"
