import MoralMap.Basic
import Mathlib.Tactic.Tauto

/-! # Theories that keep every combination free of clashes

Each theory ranks worlds by up to four whole-number scores, in order of importance. -/

namespace MoralMap
open Multiset

/-- Add up `f` over everyone. -/
def stat (f : ℤ → ℤ) (X : Pop) : ℤ := (X.map f).sum

@[simp] theorem stat_add (f) (X Y : Pop) : stat f (X + Y) = stat f X + stat f Y := by simp [stat]
@[simp] theorem stat_zero (f) : stat f 0 = 0 := by simp [stat]
@[simp] theorem stat_single (f) (x : ℤ) : stat f {x} = f x := by simp [stat]
@[simp] theorem stat_lives (f) (n : ℕ) (x : ℤ) : stat f (lives n x) = n * f x := by simp [stat, lives]
@[simp] theorem stat_cons (f) (x : ℤ) (X : Pop) : stat f (x ::ₘ X) = f x + stat f X := by simp [stat]

/-- number of people -/
def fsize : ℤ → ℤ := fun _ => 1
/-- total welfare -/
def ftot : ℤ → ℤ := fun w => w
/-- shortfall of terrible lives (below -3) -/
def fter : ℤ → ℤ := fun w => if w ≤ -3 then w + 3 else 0
/-- shortfall of bad lives (below 0) -/
def fsuf : ℤ → ℤ := fun w => if w ≤ 0 then w else 0
/-- shortfall below a flourishing life (below 4) -/
def fgap : ℤ → ℤ := fun w => if w ≤ 4 then w - 4 else 0
/-- excess of excellent lives (above 3) -/
def fexc : ℤ → ℤ := fun w => if 3 ≤ w then w - 3 else 0
/-- minus one for each good life -/
def fgood : ℤ → ℤ := fun w => if 0 < w then -1 else 0
/-- minus one for each terrible or barely good life -/
def fbnd : ℤ → ℤ := fun w => if w ≤ -4 then -1 else if 1 ≤ w ∧ w ≤ 3 then -1 else 0
/-- terrible lives count against, each excellent life pays off one unit -/
def fdebt : ℤ → ℤ := fun w => if w ≤ -3 then -w - 3 else if 4 ≤ w then -1 else 0

/-- everybody (and there is somebody) is at level 4 or above -/
def Top (X : Pop) : Prop := X ≠ 0 ∧ ∀ w ∈ X, 4 ≤ w
open Classical in
noncomputable def top (X : Pop) : ℤ := if Top X then 1 else 0

/-- Compare by `a`, then `b`, then `c`, then `d`. -/
def lex4 (a b c d : Pop → ℤ) (X Y : Pop) : Prop :=
  a Y < a X ∨ (a X = a Y ∧ (b Y < b X ∨ (b X = b Y ∧ (c Y < c X ∨ (c X = c Y ∧ d Y ≤ d X)))))

theorem lex4_refl (a b c d) : Reflexive' (lex4 a b c d) := by intro X; simp [lex4]
theorem lex4_trans (a b c d) : Transitive' (lex4 a b c d) := by
  intro X Y Z h1 h2; unfold lex4 at *; omega
theorem lex4_complete (a b c d) : Complete' (lex4 a b c d) := by
  intro X Y; unfold lex4; omega

macro "unf" : tactic => `(tactic| simp only [fsize, ftot, fter, fsuf, fgap, fexc, fgood, fbnd, fdebt] at *)
macro "fin" : tactic => `(tactic| (repeat' split at *) <;> omega)

/-- What is true of any world of good lives. -/
theorem goodFacts (Y : Pop) (h : Good Y) : stat fter Y = 0 ∧ stat fsuf Y = 0 ∧ 0 ≤ stat fexc Y ∧
    stat fsize Y ≤ stat ftot Y ∧ stat fgap Y ≤ 0 ∧ stat fgood Y = - stat fsize Y ∧ 0 ≤ stat fsize Y ∧
    stat fbnd Y ≤ 0 ∧ stat fdebt Y ≤ 0 ∧ (Y ≠ 0 → 1 ≤ stat fsize Y) := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons a Y ih =>
    have h1 := ih (fun w hw => h w (mem_cons_of_mem hw))
    have h2 := h a (mem_cons_self a Y)
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := h1
    simp only [stat_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩ <;> unf <;> fin

theorem badFacts (Y : Pop) (h : Bad Y) : stat fter Y ≤ 0 ∧ stat fsuf Y = stat ftot Y ∧ stat fexc Y = 0 ∧
    stat ftot Y ≤ - stat fsize Y ∧ stat fgap Y ≤ 0 ∧ stat fgood Y = 0 ∧ 0 ≤ stat fsize Y ∧
    stat fbnd Y ≤ 0 ∧ 0 ≤ stat fdebt Y ∧ (Y ≠ 0 → 1 ≤ stat fsize Y) := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons a Y ih =>
    have h1 := ih (fun w hw => h w (mem_cons_of_mem hw))
    have h2 := h a (mem_cons_self a Y)
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := h1
    simp only [stat_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩ <;> unf <;> fin

/-- Barely good lives (levels 1 to 3). -/
theorem lowFacts (Y : Pop) (h : Within 1 3 Y) : stat fter Y = 0 ∧ stat fsuf Y = 0 ∧ stat fexc Y = 0 ∧
    stat ftot Y ≤ 3 * stat fsize Y ∧ stat fgap Y = stat ftot Y - 4 * stat fsize Y ∧ stat fgood Y = - stat fsize Y ∧
    stat fsize Y ≤ stat ftot Y ∧
    stat fbnd Y = - stat fsize Y ∧ stat fdebt Y = 0 ∧ 0 ≤ stat fsize Y ∧ (Y ≠ 0 → 1 ≤ stat fsize Y) := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons a Y ih =>
    have h1 := ih (fun w hw => h w (mem_cons_of_mem hw))
    have h2 := h a (mem_cons_self a Y)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := h1
    simp only [stat_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩ <;> unf <;> fin

/-- Mildly bad lives (levels -3 to -1). -/
theorem mildFacts (Y : Pop) (h : Within (-3) (-1) Y) : stat fter Y = 0 ∧ stat fexc Y = 0 ∧
    stat fgood Y = 0 ∧ -3 * stat fsize Y ≤ stat ftot Y ∧ stat ftot Y ≤ - stat fsize Y ∧ 
    stat fbnd Y = 0 ∧ stat fdebt Y = 0 ∧ 0 ≤ stat fsize Y ∧ (Y ≠ 0 → 1 ≤ stat fsize Y) := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons a Y ih =>
    have h1 := ih (fun w hw => h w (mem_cons_of_mem hw))
    have h2 := h a (mem_cons_self a Y)
    obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h1
    simp only [stat_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩ <;> unf <;> fin

theorem relFacts (X Y : Pop) (h : Rel (fun a b : ℤ => b ≤ a) X Y) :
    stat fter Y ≤ stat fter X ∧ stat fsuf Y ≤ stat fsuf X ∧ stat fexc Y ≤ stat fexc X ∧ stat fgap Y ≤ stat fgap X ∧
    stat fsize X = stat fsize Y ∧ stat fdebt X ≤ stat fdebt Y ∧ stat ftot Y ≤ stat ftot X ∧
    (X = Y ∨ stat ftot Y < stat ftot X) := by
  induction h with
  | zero => simp
  | @cons a b as bs hab _ ih =>
    obtain ⟨_, _, _, _, _, _, _, h8⟩ := ih
    simp only [stat_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    any_goals (clear h8; unf; fin)
    rcases h8 with h8 | h8
    · rcases eq_or_lt_of_le hab with e | e
      · left; rw [h8, e]
      · right; subst h8; simp only [ftot]; omega
    · right; simp only [ftot] at *; omega

/-- Concave scores favour equal worlds with a greater total. -/
theorem concave (f : ℤ → ℤ) (c : ℤ) (hf : f = fun w => if w ≤ c then w - c else 0) (n : ℕ) (x : ℤ) (B : Pop)
    (hn : card B = n) (h : B.sum < n * x) : stat f B ≤ n * f x := by
  have h1 : ∀ B : Pop, stat f B ≤ 0 ∧ stat f B ≤ B.sum - c * card B := by
    intro B
    induction B using Multiset.induction_on with
    | empty => simp
    | cons a B ih =>
      simp only [stat_cons, sum_cons, card_cons, hf] at *
      push_cast; constructor
      · split <;> omega
      · have : c * ((card B : ℤ) + 1) = c * card B + c := by ring
        rw [this]; split <;> omega
  obtain ⟨h2, h3⟩ := h1 B
  by_cases hx : x ≤ c
  · have : f x = x - c := by simp [hf, hx]
    rw [this]; rw [hn] at h3; nlinarith
  · have : f x = 0 := by simp [hf, hx]
    rw [this]; simpa using h2

theorem stat_size (X : Pop) : stat fsize X = card X := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a X ih => simp only [stat_cons, ih, fsize, card_cons]; push_cast; ring
theorem stat_tot (X : Pop) : stat ftot X = X.sum := by simp [stat, show ftot = id from rfl]

theorem equalityFacts (n : ℕ) (x : ℤ) (B : Pop) (hn : card B = n) (h : B.sum < n * x) :
    stat fter B ≤ stat fter (lives n x) ∧ stat fsuf B ≤ stat fsuf (lives n x) ∧ stat fgap B ≤ stat fgap (lives n x) ∧
    stat fsize (lives n x) = stat fsize B ∧ stat ftot B < stat ftot (lives n x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [stat_lives]; exact concave fter (-3) (by funext w; simp [fter]) n x B hn h
  · rw [stat_lives]; exact concave fsuf 0 (by funext w; simp [fsuf]) n x B hn h
  · rw [stat_lives]; exact concave fgap 4 (by funext w; simp [fgap]) n x B hn h
  · rw [stat_size, stat_size]; simp [hn]
  · rw [stat_tot, stat_tot]; simpa using h

theorem debtEquality (n : ℕ) (x : ℤ) (B : Pop) (hn : card B = n) (h : B.sum < n * x) :
    max 0 (stat fdebt (lives n x)) ≤ max 0 (stat fdebt B) := by
  have h1 : ∀ B : Pop, - B.sum - 3 * card B ≤ stat fdebt B := by
    intro B
    induction B using Multiset.induction_on with
    | empty => simp
    | cons a B ih =>
      simp only [stat_cons, sum_cons, card_cons, fdebt] at *
      push_cast; split <;> (try split) <;> omega
  have h2 := h1 B
  rw [stat_lives]
  by_cases hx : x ≤ -3
  · have : fdebt x = -x - 3 := by simp [fdebt, hx]
    rw [this]; rw [hn] at h2
    exact max_le_max le_rfl (by nlinarith)
  · have : fdebt x ≤ 0 := by simp only [fdebt]; split <;> (try split) <;> omega
    have hn' : (0 : ℤ) ≤ n := by positivity
    have : (n : ℤ) * fdebt x ≤ 0 := by nlinarith
    rw [max_eq_left this]; exact le_max_left _ _

/-! ## Facts about `top` -/
theorem top_01 (X : Pop) : top X = 0 ∨ top X = 1 := by unfold top; split <;> simp
theorem top_eq_zero {X : Pop} {w : ℤ} (hw : w ∈ X) (h : w < 4) : top X = 0 := by
  unfold top; rw [if_neg]; intro ht; have := ht.2 w hw; omega
theorem top_lives {n : ℕ} {x : ℤ} (hn : 0 < n) (hx : 4 ≤ x) : top (lives n x) = 1 := by
  unfold top; rw [if_pos]
  refine ⟨fun h => ?_, fun w hw => by rw [eq_of_mem_replicate hw]; exact hx⟩
  have := congrArg card h; simp at this; omega
theorem top_rel (X Y : Pop) (h : Rel (fun a b : ℤ => b ≤ a) X Y) : top Y ≤ top X := by
  have key : Top Y → Top X := by
    rintro ⟨h1, h2⟩
    refine ⟨fun e => h1 ?_, fun w hw => ?_⟩
    · subst e; exact rel_zero_left.1 h
    · obtain ⟨b, hb, hab⟩ := exists_mem_of_rel_of_mem h hw
      have := h2 b hb; omega
  unfold top; by_cases h1 : Top Y
  · rw [if_pos h1, if_pos (key h1)]
  · rw [if_neg h1]; split <;> simp
theorem top_equality (n : ℕ) (x : ℤ) (B : Pop) (hn : card B = n) (h : B.sum < n * x) : top B ≤ top (lives n x) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; rw [card_eq_zero] at hn; subst hn; simp at h
  by_cases hx : 4 ≤ x
  · rw [top_lives h0 hx]; rcases top_01 B with h | h <;> omega
  · have : ∃ w ∈ B, w < 4 := by
      by_contra hc; push_neg at hc
      have h4 : ∀ B : Pop, (∀ w ∈ B, 4 ≤ w) → 4 * (card B : ℤ) ≤ B.sum := by
        intro B
        induction B using Multiset.induction_on with
        | empty => simp
        | cons a B ih =>
          intro hB
          have := ih (fun w hw => hB w (mem_cons_of_mem hw)); have := hB a (mem_cons_self a B)
          simp only [sum_cons, card_cons]; push_cast; omega
      have := h4 B hc; rw [hn] at this
      have hn' : (0 : ℤ) < n := by exact_mod_cast h0
      nlinarith
    obtain ⟨w, hw, hw'⟩ := this
    rw [top_eq_zero hw hw']; rcases top_01 (lives n x) with h | h <;> omega

end MoralMap
