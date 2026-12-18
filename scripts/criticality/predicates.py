"""Sparse numerical reference for Hstar.Diffusion.Quadratic.PredicateTable.

Inputs must have sound Horn witnesses, including disjointness proofs. The
structural checks here cannot establish those semantic facts. Use Fraction
weights for exact evaluation or floats for exploratory optimization.
"""

from dataclasses import dataclass
from math import isclose


@dataclass(frozen=True)
class Table:
    """Event and production indices are zero based.

    Each gate is a tuple (operation, *indices). Leaves read the previous event
    vector. 'best' and 'disjoint' read earlier gates in this round. Missing
    (event, production) entries contribute zero. Each binary label selects
    two events for the rate, using the empty event for an uncertified side.
    """

    events: int
    nullaries: int
    generators: tuple[tuple[int, int], ...]  # event, nullary
    gates: tuple[tuple, ...]
    rules: tuple[tuple[int, int, int], ...]  # event, binary, gate
    sides: tuple[tuple[int, int], ...]  # left and right event per binary

    def __post_init__(self):
        def check(i, size):
            if not isinstance(i, int) or not 0 <= i < size:
                raise ValueError(f"index {i} outside [0, {size})")

        if min(self.events, self.nullaries, len(self.sides)) < 1:
            raise ValueError("empty signature or event set")
        arity = dict(miss=0, all=0, left=1, right=1, both=2, either=2, best=2, disjoint=2)
        for k, (op, *args) in enumerate(self.gates):
            if arity.get(op) != len(args):
                raise ValueError(f"invalid gate {k}")
            for i in args:
                check(i, k if op in ("best", "disjoint") else self.events)
        for i, a in self.generators:
            check(i, self.events)
            check(a, self.nullaries)
        for i, b, k in self.rules:
            check(i, self.events)
            check(b, len(self.sides))
            check(k, len(self.gates))
        for i, j in self.sides:
            check(i, self.events)
            check(j, self.events)
        if len(set(self.generators)) != len(self.generators) or len(
            {(i, b) for i, b, _ in self.rules}
        ) != len(self.rules):
            raise ValueError("combine competing proofs in a single gate")

    def _gates(self, v):
        g = []
        for op, *a in self.gates:
            if op == "miss":
                x = 0
            elif op == "all":
                x = 1
            elif op in ("left", "right"):
                x = v[a[0]]
            else:
                i, j = a
                if op == "both":
                    x = v[i] * v[j]
                elif op == "either":
                    x = v[i] + (1 - v[i]) * v[j]
                elif op == "best":
                    x = max(g[i], g[j])
                else:
                    x = g[i] + g[j]
            g.append(x)
        return g

    def evaluate_graph(self, weights, rounds, inside, members):
        """Seed from certified inside masses. Return the adjoint on graph nodes.

        members[i] is a set of nodes proved to satisfy event i. A node may
        occur in many events. Feed the last result to the graph's reverse pass.
        """
        if len(members) != self.events:
            raise ValueError("one node set per event required")
        seed = []
        for nodes in members:
            if not isinstance(nodes, (set, frozenset)):
                raise ValueError("use a set to exclude repeated nodes")
            if any(not isinstance(e, int) or not 0 <= e < len(inside) for e in nodes):
                raise ValueError("invalid node index")
            seed.append(sum(inside[e] for e in nodes))
        rate, final, dw, ds = self.evaluate(weights, rounds, seed)
        dz = [0] * len(inside)
        for nodes, d in zip(members, ds):
            for e in nodes:
                dz[e] += d
        return rate, final, dw, dz

    def evaluate(self, weights, rounds, seed=None):
        """Return rate, final floors, weight gradient and seed gradient.

        Weights are unconditional, nullaries first. The gradient differentiates
        the ambient expression before simplex normalization. A graph-derived
        seed requires propagating its gradient through the graph as well.
        Ties select the old floor or the first alternative, giving one branch
        derivative. Only event vectors are saved between rounds.
        """
        if len(weights) != self.nullaries + len(self.sides) or rounds < 0:
            raise ValueError("invalid weights length or round count")
        total = sum(weights)
        if not all(0 <= x <= 1 for x in weights) or not (
            isclose(total, 1, rel_tol=1e-12) if isinstance(total, float) else total == 1
        ):
            raise ValueError("expected normalized production probabilities")
        v = [0] * self.events if seed is None else list(seed)
        if len(v) != self.events or not all(0 <= x <= 1 for x in v):
            raise ValueError("invalid seed")
        binary = weights[self.nullaries:]
        reset = [0] * self.events
        for i, a in self.generators:
            reset[i] += weights[a]
        history = []
        for _ in range(rounds):
            history.append(v)
            g = self._gates(v)
            nxt = reset.copy()
            for i, b, k in self.rules:
                nxt[i] += binary[b] * g[k]
            v = [max(x, y) for x, y in zip(v, nxt)]
        final = v
        dw = [0] * len(weights)
        dv = [0] * self.events
        rate = 0
        for b, (i, j) in enumerate(self.sides):
            coeff = 2 - final[i] - final[j]
            rate += binary[b] * coeff
            dw[self.nullaries + b] += coeff
            dv[i] -= binary[b]
            dv[j] -= binary[b]
        for old in reversed(history):
            g = self._gates(old)
            # A strict increase is exactly the active update branch.
            dy = [d if x < y else 0 for x, y, d in zip(old, v, dv)]
            dv = [d - e for d, e in zip(dv, dy)]
            for i, a in self.generators:
                dw[a] += dy[i]
            dg = [0] * len(g)
            for i, b, k in self.rules:
                dw[self.nullaries + b] += dy[i] * g[k]
                dg[k] += dy[i] * binary[b]
            for k in reversed(range(len(g))):
                op, *a = self.gates[k]
                d = dg[k]
                if op in ("left", "right"):
                    dv[a[0]] += d
                elif op in ("both", "either"):
                    i, j = a
                    dv[i] += d * (old[j] if op == "both" else 1 - old[j])
                    dv[j] += d * (old[i] if op == "both" else 1 - old[i])
                elif op == "best":
                    i, j = a
                    dg[i if g[i] >= g[j] else j] += d
                elif op == "disjoint":
                    i, j = a
                    dg[i] += d
                    dg[j] += d
            v = old
        return rate, final, dw, dv


def skj_table():
    """Mirror SKJEvent.table. Weights follow S, K, J, TOP, BOT, app, join."""
    empty, top, head, eraser = range(4)
    app, join = range(2)
    return Table(
        events=4,
        nullaries=5,
        generators=((top, 3), (head, 1), (head, 3), (head, 4), (eraser, 3), (eraser, 4)),
        gates=(
            ("left", top),
            ("either", top, top),
            ("left", head),
            ("both", eraser, eraser),
            ("best", 1, 3),
        ),
        rules=((top, app, 0), (top, join, 1), (head, app, 0), (head, join, 1),
               (eraser, app, 2), (eraser, join, 4)),
        sides=((eraser, empty), (top, top)),
    )
