"""Test causal composition laws on every binary operation through length two."""

from itertools import product


def compose(f, g):
    """The first two entries specify length one, the last four length two."""
    return tuple(f[x] if i < 2 else f[x + 2] for i, x in enumerate(g))


def project(f):
    """The first bit comes from the answer on the corresponding prefix."""
    return f[:2] + tuple(2 * f[i // 2] + (x % 2) for i, x in enumerate(f[2:]))


def main():
    ops = list(product(range(2), range(2), *([range(4)] * 4)))
    eraser = (0, 1, 0, 1, 0, 1)
    assert project(eraser) == (0, 1, 0, 1, 2, 3)
    first, second = set(ops), set(ops)
    for f in ops:
        for g in ops:
            result = project(compose(f, g))
            if result != compose(project(f), g):
                first.discard(g)
            if result != compose(f, project(g)):
                second.discard(f)
    causal = {f for f in ops if project(f) == f}
    instantaneous = {
        f for f in causal if all(f[i] % 2 == f[i + 2] % 2 for i in (2, 3))
    }
    probe = {f for f in ops if project(compose(f, eraser)) == f}
    assert first == causal
    assert second == probe == instantaneous
    print(f"{len(ops) ** 2} pairs, {len(first)} first stages, {len(second)} second stages")


if __name__ == "__main__":
    main()
