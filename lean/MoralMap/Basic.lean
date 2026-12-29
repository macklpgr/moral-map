import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Principles for comparing populations

A population is a finite multiset of lifetime welfare levels. Levels are integers and `0` is
neutral. `R X Y` reads "`X` is at least as good as `Y`". Levels 1 to 3 are the three smallest
steps above neutral.
-/

namespace MoralMap

abbrev Pop := Multiset ℤ

/-- `n` lives, all at level `x`. -/
abbrev lives (n : ℕ) (x : ℤ) : Pop := Multiset.replicate n x

variable (R : Pop → Pop → Prop)

/-- Strictly better. -/
def Better (X Y : Pop) : Prop := R X Y ∧ ¬ R Y X

def Within (a b : ℤ) (B : Pop) : Prop := ∀ w ∈ B, a ≤ w ∧ w ≤ b
def Good (B : Pop) : Prop := ∀ w ∈ B, 0 < w
def Bad (B : Pop) : Prop := ∀ w ∈ B, w < 0

def Reflexive' : Prop := ∀ X, R X X
def Transitive' : Prop := ∀ X Y Z, R X Y → R Y Z → R X Z
def Complete' : Prop := ∀ X Y, R X Y ∨ R Y X

/-- S. People who exist either way, equally well off, make no difference. -/
def Separable : Prop := ∀ X Y Z, R (X + Z) (Y + Z) ↔ R X Y

/-- P. Same number of people, matched one to one, nobody worse off, somebody better off: better. -/
def Pareto : Prop := ∀ X Y, Multiset.Rel (fun a b : ℤ => b ≤ a) X Y → X ≠ Y → Better R X Y

/-- E. Same number of people, perfectly equal, greater total: better (Ng's Non-Antiegalitarianism). -/
def Equality : Prop := ∀ (n : ℕ) (x : ℤ) (B : Pop), Multiset.card B = n → B.sum < n * x →
  Better R (lives n x) B

/-- N. Arrhenius's General Non-Extreme Priority. A large enough loss to enough very well-off people
outweighs a one-step gain to one person. The losers land in the band from 1 to `y`, as in the published condition.
`MoralMap.PriorityAll` is the stricter reading, for every ceiling `y`. -/
def Priority : Prop := ∀ z : ℤ, ∃ (u y : ℤ) (n : ℕ), 3 ≤ y ∧ y < u ∧ 0 < n ∧
  ∀ x, u ≤ x → ∀ B : Pop, Multiset.card B = n → Within 1 y B → ∀ F : Pop,
    R (lives n x + {z} + F) (B + {z + 1} + F)

/-- M. Adding a good life does not make things worse. -/
def MereAddition : Prop := ∀ (X : Pop) (x : ℤ), 0 < x → R ({x} + X) X

/-- B. Adding a bad life makes things worse. -/
def BadAddition : Prop := ∀ (X : Pop) (x : ℤ), x < 0 → Better R X ({x} + X)

/-- D. Adding good lives is at least as good as adding bad lives (Arrhenius's Non-Sadism). -/
def NonSadism : Prop := ∀ X Y Z : Pop, Good Y → Bad Z → Y ≠ 0 → Z ≠ 0 → R (Y + X) (Z + X)

/-- Q. Avoid the Repugnant Conclusion. -/
def Quality : Prop := ∃ (n : ℕ) (u y : ℤ), 3 ≤ y ∧ y < u ∧ 0 < n ∧
  ∀ B : Pop, B ≠ 0 → Within 1 y B → R (lives n u) B

/-- V. Avoid the Very Repugnant Conclusion. -/
def VeryQuality : Prop := ∃ (n : ℕ) (u y : ℤ) (m : ℕ) (x : ℤ), 3 ≤ y ∧ y < u ∧ 0 < n ∧ 0 < m ∧ x < 0 ∧
  ∀ B : Pop, B ≠ 0 → Within 1 y B → R (lives n u) (B + lives m x)

/-- U. Adding a good life does not make things better. This is one half of the neutrality intuition: it does not
say that adding a good life is no worse. -/
def NoGain : Prop := ∀ (X : Pop) (x : ℤ), 0 < x → R X ({x} + X)

/-- O. Some life is so bad that adding it, with any good lives, never makes things better. -/
def NoCompensation : Prop := ∃ x : ℤ, x < 0 ∧ ∀ X Y : Pop, Good Y → R X ({x} + Y + X)

/-- W. Avoid the Reverse Repugnant Conclusion. -/
def ReverseQuality : Prop := ∃ (n : ℕ) (u y : ℤ), y ≤ -3 ∧ u < y ∧ 0 < n ∧
  ∀ B : Pop, B ≠ 0 → Within y (-1) B → R B (lives n u)

/-- X. Some world of good lives is better than an empty one. -/
def Existence : Prop := ∃ Y : Pop, Good Y ∧ Better R Y 0

end MoralMap
