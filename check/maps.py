"""Check the two tabulations against one another on every subset of principles."""
from itertools import combinations
from pathlib import Path
import json

LETTERS = "SPENMBDQVUOWX"
LEAN = Path(__file__).resolve().parents[1] / "lean"


def family(entries, expected):
    sets = {frozenset(word) for word in entries}
    assert len(sets) == len(entries) == expected
    assert all(len(word) == len(set(word)) and set(word) <= set(LETTERS) for word in entries)
    assert not any(a < b for a in sets for b in sets)
    return sets


def verify(file, name, n_clashes, n_rankings):
    data = json.loads((LEAN / file).read_text())
    clashes = family(data["clashes"], n_clashes)
    rankings = family([row[-1] for row in data["theories"]], n_rankings)
    choices = set()
    for count in range(len(LETTERS) + 1):
        for members in combinations(LETTERS, count):
            keep = frozenset(members)
            blocked = any(clash <= keep for clash in clashes)
            possible = any(keep <= ranking for ranking in rankings)
            assert blocked != possible, (name, members)
            if possible:
                choices.add(keep)
    best = max(map(len, choices))
    omissions = sorted("".join(p for p in LETTERS if p not in keep)
                       for keep in choices if len(keep) == best)
    assert best == 10 and omissions == sorted(["NQU", "EUO", "NMX", "NMU", "ENU"])
    print(f"{name}: 8192 subsets, {len(choices)} consistent, "
          f"{len(clashes)} minimal clashes, {len(rankings)} maximal consistent sets")
    print("Smallest omissions:", ", ".join(omissions))
    return choices


if __name__ == "__main__":
    loose = verify("map.json", "Loose", 27, 16)
    strict = verify("strict.json", "Strict", 26, 14)
    assert strict <= loose
