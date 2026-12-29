# The price of ranking worlds

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Hexagon v1](https://hexagonmath.org/2612.11318v1) · [Interactive essay](https://mackgrenfell.com/writing/the-moral-map) · [Lean statements](lean/Audit.lean) · [Loop checks](check/loops.py)

Which moral principles about populations can be held together? We take thirteen and settle all $2^{13}$ combinations, for every finite population with integer welfare.

**Every complete and transitive ranking violates at least three of the thirteen, and there are exactly five ways to violate only three.** This holds in a loose reading of the principles, in a strict one, and in every reading between.

| reading | minimal clashes | maximal consistent sets |
|---|---|---|
| strict | 26 | 14 |
| loose | 27 | 16 |

Each maximal set comes with an explicit ranking, so the list of clashes is provably complete.

The price of three depends on the setting. It falls to one if some lives are infinitely better or worse than others. Letting worlds be incomparable changes nothing by itself, but it falls to zero if the principles are then read permissively. It also falls to zero if "at least as good as" need not be transitive.

## What is and isn't new

Most of the clashes are known, or close variants of known ones. The repair of Arrhenius's sixth theorem is due to Thomas and Thornley, and the first counterexample to its original form to Sarkisyan. Computer searches for such clashes go back to Geist and Endriss. What we have not found elsewhere is a ranking of all finite populations for every consistent set, and with it the "exactly five ways" result. We know Carlson (1998) only through its published extract and other authors' accounts.

Our comparison without transitivity satisfies Maximality as in [Arrhenius (2022), §7](https://www.iffs.se/media/23552/population-paradoxes-without-transitivity.pdf). It violates his Dominance Addition. A population of two at levels 6 and 1 ties a single life at level 5, where Dominance Addition requires a strict improvement.

## Checks

~~~sh
python3 -B check/maps.py
python3 -B check/loops.py
(cd paper && tectonic main.tex)
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
~~~

`maps.py` checks all 8,192 subsets against each pair of lists in the [loose](lean/map.json) and [strict](lean/strict.json) maps. `loops.py` builds a concrete loop of worlds for each clash and checks every step. The Lean files prove every theorem and proposition in the paper, and `Audit.lean` lists the main ones. The [axiom reports](lean/audit-output.txt) list only propext, Classical.choice and Quot.sound.

The proofs were compiled file by file with Lean 4.37.1 against an existing Mathlib build. `lake build` from a fresh clone has not been run.

Compare the Python results with the [recorded output](check/output.txt). The maps and proofs are the files from the first Hexagon edition. The release includes the original PDF and source archive with the Lean files in `anc/lean/`.

## Authorship and review

Mack Grenfell directed the work. Claude (Anthropic) developed the mathematics, wrote the Lean proofs and drafted the paper. Separate Claude instances rederived the loose map, raised objections that led to the strict reading, and checked both maps against the formal statements. Codex (OpenAI) replayed the proofs and revised the text.

No person has checked the proofs or whether the formal principles capture their intended meanings. This preprint has not been peer reviewed. Please open an issue if you find an error or an earlier result.

The code is [MIT licensed](LICENSE). The paper is under [CC BY 4.0](paper/LICENSE).
