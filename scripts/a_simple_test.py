"""Quick checks for scripts/a_simple.py.

Run from a scratch directory with the Python environment of pomagma-private:
    ../pomagma-private/.venv/bin/python -m pytest scripts/a_simple_test.py
"""

from random import Random

import pytest

import a_simple as a
import generic_pair_search as gps

FUEL = 30000
MAX_COMPLEXITY = 1e7


def converges(term):
    return a.compile_term(term).converges(FUEL, MAX_COMPLEXITY)


def test_compile_basics():
    assert not converges(a.BOT)
    assert converges(a.TOP)
    assert converges(a.I)
    assert not converges(a.I(a.BOT))
    assert converges(a.fst(a.pair(a.TOP, a.BOT)))
    assert not converges(a.snd(a.pair(a.TOP, a.BOT)))
    assert not converges(a.DIV(a.BOT))
    assert converges(a.DIV(a.I))


def test_from_generic_round_trip():
    body = gps.app(gps.lam("x", gps.app(gps.var("x"), gps.TOP)), gps.I)
    assert converges(a.from_generic(body))


@pytest.mark.parametrize("name", ["simple", "flat", "self", "merged"])
def test_named_cases_agree(name):
    counts = a.compare(a.CANDIDATES[name](), list(a.NAMED_CASES.items()), FUEL, 80, MAX_COMPLEXITY)
    assert counts["unsound"] == 0
    assert counts["missing"] == 0
    assert counts["agree"] == len(a.NAMED_CASES)


def test_simple_forwarding_sample():
    bodies = list(a.forwarding_bodies(Random(0), depth=3, samples=60))
    counts = a.compare(a.CANDIDATES["simple"](), bodies, FUEL, 80, MAX_COMPLEXITY)
    assert counts["unsound"] == 0
    assert counts["missing"] == 0


def test_forwarding_test_is_needed():
    """A nested forwarding defect is detected only with the recursive test."""
    z, e = gps.var("z"), gps.var("e")
    field = gps.lam("e", gps.app(z, gps.app(gps.S, e)))
    body = gps.app(gps.R, gps.lam("z", gps.app(gps.S, gps.BOT, field)), gps.BOT, gps.BOT)
    assert a.generic_verdict(body, 80) == "success"
    assert a.candidate_converges(a.CANDIDATES["simple"](), body, FUEL, MAX_COMPLEXITY)
    # Bounded evidence only: the ablated candidate does not converge within fuel.
    assert not a.candidate_converges(a.CANDIDATES["no-forwarding"](), body, 300, 1e5)


def test_nested_binders_agree():
    """Retractions applied to another binder's section, in both orders."""
    q, t = gps.var("q"), gps.var("t")
    bodies = [
        (None, gps.bind("q", "t", gps.app(gps.R, gps.app(t, gps.BOT), gps.BOT))),
        (None, gps.bind("q", "t", gps.app(q, gps.app(gps.S, gps.BOT), gps.BOT))),
        *a.nested_bodies(Random(1), depth=2, samples=30),
    ]
    for name in ["inside", "raise-inside", "self", "merged"]:
        counts = a.compare(a.CANDIDATES[name](), bodies, FUEL, 80, MAX_COMPLEXITY)
        assert counts["unsound"] == 0
        assert counts["missing"] == 0


def test_self_marker_needs_the_decoder():
    """Without TOP in the decoder, the self-marked chain misses an easy case."""
    body = gps.app(gps.R, gps.app(gps.S, gps.BOT, gps.TOP), gps.BOT, gps.BOT)
    assert a.generic_verdict(body, 80) == "success"
    assert a.candidate_converges(a.CANDIDATES["self"](), body, FUEL, MAX_COMPLEXITY)
    # Bounded evidence only: the merged self-marked chain gives BOT at width one.
    assert not a.candidate_converges(a.CANDIDATES["self-merged"](), body, FUEL, MAX_COMPLEXITY)


def test_self_marker_misses_a_section_field():
    """AS7 counterexample, proved in Lean as ASelfChain.term_lt_A.

    The field s BOT BOT | z is a section of the marker's own width, so the
    self-marked check decodes it instead of rejecting it.
    """
    z = gps.var("z")
    field = gps.join(z, gps.app(gps.S, gps.BOT, gps.BOT))
    body = gps.app(gps.R, gps.lam("z", gps.app(gps.S, gps.BOT, field)), gps.BOT, gps.BOT)
    assert a.generic_verdict(body, 80) == "success"
    assert a.candidate_converges(a.CANDIDATES["inside"](), body, FUEL, MAX_COMPLEXITY)
    # Bounded evidence here; the Lean proof shows every chain pair gives BOT.
    assert not a.candidate_converges(a.CANDIDATES["self"](), body, FUEL, MAX_COMPLEXITY)
