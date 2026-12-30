"""Find single generators of the substitution, constant and join combinators.

Search G x = x a1 ... an for words over identity, constant, join and
substitution. Try three successive applications of G starting from G.
The search uses only head reduction with a step limit. Failure to find
a reduction leaves an equation open. SinglePoint.lean checks a success
directly in every combinatory algebra.
"""

from itertools import permutations, product

Term = str | tuple["Term", "Term"]


def reduce_head(word: tuple[str, ...], x: str, limit: int = 64) -> str | None:
    """Return a bare output combinator if G x exposes one within the limit."""
    stack: list[Term] = list(reversed(word))
    head: Term = x
    for _ in range(limit):
        if isinstance(head, tuple):
            head, arg = head
            stack.append(arg)
        elif not stack:
            return head
        elif head == "G":
            head = stack.pop()
            stack.extend(reversed(word))
        elif head == "I":
            head = stack.pop()
        elif head == "K" and len(stack) >= 2:
            head = stack.pop()
            stack.pop()
        elif head == "S" and len(stack) >= 3:
            head, g, y = stack.pop(), stack.pop(), stack.pop()
            stack.extend(((g, y), y))
        else:
            return None
    return None


def search(max_length: int = 5):
    for n in range(max_length + 1):
        for word in product("IKJS", repeat=n):
            for a, b, c in permutations("SKJ"):
                if (
                    reduce_head(word, "G") == a
                    and reduce_head(word, a) == b
                    and reduce_head(word, b) == c
                ):
                    yield "".join(word), a + b + c


if __name__ == "__main__":
    for spelling, outputs in search():
        print(spelling, outputs)
