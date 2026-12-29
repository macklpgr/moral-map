import MoralMap.Clashes
import Mathlib.Algebra.Group.Prod

/-! # A coarser scale: some lives are infinitely better than others

Levels are now pairs `(a, b)`, compared by `a` first and `b` second. A small step changes `b` by one. No number of
small steps reaches the next `a`. Neutral is `(0, 0)`, barely good is `(0, 1)` to `(0, 3)`, and so on. The thirteen
principles are restated word for word. -/

namespace MoralMap.Scale
open Multiset

abbrev Lev := ℤ × ℤ
abbrev World := Multiset Lev

def lt (x y : Lev) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)
def le (x y : Lev) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)
def small (b : ℤ) : Lev := (0, b)
/-- one small step up -/
def step (z : Lev) : Lev := (z.1, z.2 + 1)
abbrev lives (n : ℕ) (x : Lev) : World := Multiset.replicate n x

variable (R : World → World → Prop)

def Better (X Y : World) : Prop := R X Y ∧ ¬ R Y X
def Within (a b : Lev) (B : World) : Prop := ∀ w ∈ B, le a w ∧ le w b
def Good (B : World) : Prop := ∀ w ∈ B, lt (small 0) w
def Bad (B : World) : Prop := ∀ w ∈ B, lt w (small 0)

structure Ranking : Prop where
  trans : ∀ X Y Z, R X Y → R Y Z → R X Z
  complete : ∀ X Y, R X Y ∨ R Y X

def S : Prop := ∀ X Y Z, R (X + Z) (Y + Z) ↔ R X Y
def P : Prop := ∀ X Y, Multiset.Rel (fun a b : Lev => le b a) X Y → X ≠ Y → Better R X Y
def E : Prop := ∀ (n : ℕ) (x : Lev) (B : World), card B = n → lt B.sum (n • x) → Better R (lives n x) B
/-- strict N -/
def N : Prop := ∀ z y : Lev, le (small 3) y → ∃ (u : Lev) (n : ℕ), lt y u ∧ 0 < n ∧
  ∀ x, le u x → ∀ B : World, card B = n → Within (small 1) y B → ∀ F : World, R (lives n x + {z} + F) (B + {step z} + F)
def M : Prop := ∀ (X : World) (x : Lev), lt (small 0) x → R ({x} + X) X
def B : Prop := ∀ (X : World) (x : Lev), lt x (small 0) → Better R X ({x} + X)
def D : Prop := ∀ X Y Z : World, Good Y → Bad Z → Y ≠ 0 → Z ≠ 0 → R (Y + X) (Z + X)
/-- strict Q -/
def Q : Prop := ∃ u y : Lev, le (small 3) y ∧ lt y u ∧ ∀ n : ℕ, 0 < n → ∀ B : World, n ≤ card B → Within (small 1) y B → R (lives n u) B
/-- strict V -/
def V : Prop := ∃ (u y : Lev) (m : ℕ) (x : Lev), le (small 3) y ∧ lt y u ∧ 0 < m ∧ lt x (small 0) ∧ ∀ n : ℕ, 0 < n →
  ∀ B : World, n ≤ card B → Within (small 1) y B → R (lives n u) (B + lives m x)
def U : Prop := ∀ (X : World) (x : Lev), lt (small 0) x → R X ({x} + X)
def O : Prop := ∃ x : Lev, lt x (small 0) ∧ ∀ X Y : World, Good Y → R X ({x} + Y + X)
/-- strict W -/
def W : Prop := ∃ u y : Lev, le y (small (-3)) ∧ lt u y ∧ ∀ n : ℕ, 0 < n → ∀ B : World, n ≤ card B → Within y (small (-1)) B → R B (lives n u)
/-- strict X -/
def X : Prop := ∃ y : Lev, lt (small 0) y ∧ ∀ r0 : ℕ, ∃ r, r0 ≤ r ∧ Better R (lives r y) 0

/-! ## A ranking that keeps twelve -/

def stat (f : Lev → ℤ) (X : World) : ℤ := (X.map f).sum
@[simp] theorem stat_add (f) (X Y : World) : stat f (X + Y) = stat f X + stat f Y := by simp [stat]
@[simp] theorem stat_zero (f) : stat f 0 = 0 := by simp [stat]
@[simp] theorem stat_single (f) (x : Lev) : stat f {x} = f x := by simp [stat]
@[simp] theorem stat_lives (f) (n : ℕ) (x : Lev) : stat f (lives n x) = n * f x := by simp [stat, lives]
@[simp] theorem stat_cons (f) (x : Lev) (X : World) : stat f (x ::ₘ X) = f x + stat f X := by simp [stat]

/-- depth of the lives that are infinitely bad -/
def deep : Lev → ℤ := fun w => if w.1 ≤ 0 then w.1 else 0
def big : Lev → ℤ := fun w => w.1
def fine : Lev → ℤ := fun w => w.2
def one : Lev → ℤ := fun _ => 1

/-- Lift infinitely bad lives first, then the biggest total. -/
def twelve (X Y : World) : Prop :=
  stat deep Y < stat deep X ∨ (stat deep X = stat deep Y ∧ (stat big Y < stat big X ∨ (stat big X = stat big Y ∧ stat fine Y ≤ stat fine X)))

theorem stat_sum (B : World) : B.sum = (stat big B, stat fine B) := by
  induction B using Multiset.induction_on with
  | empty => rfl
  | cons a B ih => rw [sum_cons, ih]; simp only [stat_cons, big, fine]; rfl
theorem stat_one (B : World) : stat one B = card B := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih => simp only [stat_cons, ih, one, card_cons]; push_cast; ring

macro "u" : tactic => `(tactic| simp only [lt, le, small, step, deep, big, fine, one] at *)
macro "cases!" : tactic => `(tactic| (repeat' split at *) <;> omega)

theorem goodF (Y : World) (h : Good Y) : stat deep Y = 0 ∧ 0 ≤ stat big Y ∧ (stat big Y = 0 → card Y ≤ stat fine Y) := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons a Y ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun w hw => h w (mem_cons_of_mem hw)); have h4 := h a (mem_cons_self a Y)
    simp only [stat_cons, card_cons]; push_cast; u
    refine ⟨?_, ?_, fun _ => ?_⟩
    · split <;> omega
    · omega
    · have := h3 (by omega); omega
theorem badF (Y : World) (h : Bad Y) : stat deep Y = stat big Y ∧ stat big Y ≤ 0 ∧ (stat big Y = 0 → stat fine Y ≤ - card Y) := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons a Y ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun w hw => h w (mem_cons_of_mem hw)); have h4 := h a (mem_cons_self a Y)
    simp only [stat_cons, card_cons]; push_cast; u
    refine ⟨?_, ?_, fun _ => ?_⟩
    · split <;> omega
    · omega
    · have := h3 (by omega); omega
theorem flatF (Y : World) (b c : ℤ) (h : Within (small b) (small c) Y) : stat deep Y = 0 ∧ stat big Y = 0 := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons a Y ih =>
    obtain ⟨h1, h2⟩ := ih (fun w hw => h w (mem_cons_of_mem hw)); have h4 := h a (mem_cons_self a Y)
    simp only [stat_cons]; u
    refine ⟨?_, ?_⟩
    · split <;> omega
    · omega

theorem twelve_ranking : Ranking twelve :=
  ⟨fun X Y Z h1 h2 => by unfold twelve at *; omega, fun X Y => by unfold twelve; omega⟩

theorem twelve_S : S twelve := by intro X Y Z; unfold twelve; simp only [stat_add]; omega
theorem twelve_M : M twelve := by
  intro X x hx; unfold twelve; simp only [stat_add, stat_single]; u; cases!
theorem twelve_B : B twelve := by
  intro X x hx; unfold Better twelve; simp only [stat_add, stat_single]; u; cases!
theorem twelve_D : D twelve := by
  intro X Y Z hY hZ hY0 hZ0
  obtain ⟨h1, h2, h3⟩ := goodF Y hY; obtain ⟨k1, k2, k3⟩ := badF Z hZ
  have := card_pos.2 hY0; have := card_pos.2 hZ0
  unfold twelve; simp only [stat_add]
  by_cases a : stat big Y = 0 <;> by_cases b : stat big Z = 0
  · have := h3 a; have := k3 b; omega
  all_goals omega
theorem twelve_P : P twelve := by
  intro X Y h hne
  have key : stat deep Y ≤ stat deep X ∧ (X = Y ∨ stat big Y < stat big X ∨ (stat big X = stat big Y ∧ stat fine Y < stat fine X)) := by
    clear hne
    induction h with
    | zero => simp
    | @cons a b as bs hab _ ih =>
      obtain ⟨h1, h2⟩ := ih
      simp only [stat_cons]
      refine ⟨?_, ?_⟩
      · clear h2; u; split <;> split <;> omega
      · by_cases e : a = b
        · subst e; rcases h2 with h2 | h2
          · left; rw [h2]
          · right; omega
        · right
          have e' : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
            by_contra hc; push_neg at hc; exact e (Prod.ext hc.1 hc.2)
          rcases h2 with h2 | h2
          · subst h2; u; omega
          · u; omega
  obtain ⟨h1, h2⟩ := key
  have h3 := h2.resolve_left hne
  unfold Better twelve; omega
theorem twelve_E : E twelve := by
  intro n x B hn h
  have h1 : ∀ B : World, stat deep B ≤ 0 ∧ stat deep B ≤ stat big B := by
    intro B
    induction B using Multiset.induction_on with
    | empty => simp
    | cons a B ih => simp only [stat_cons]; u; split <;> omega
  obtain ⟨h2, h3⟩ := h1 B
  rw [stat_sum] at h
  have h4 : stat deep B ≤ stat deep (lives n x) := by
    rw [stat_lives]; simp only [lt, Prod.smul_fst, nsmul_eq_mul] at h
    by_cases hx : x.1 ≤ 0
    · have : deep x = x.1 := by simp [deep, hx]
      rw [this]; omega
    · have : deep x = 0 := by simp [deep, hx]
      rw [this]; omega
  simp only [lt, Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul] at h
  have h5 : stat big (lives n x) = n * x.1 := by rw [stat_lives]; rfl
  have h6 : stat fine (lives n x) = n * x.2 := by rw [stat_lives]; rfl
  rw [← h5, ← h6] at h
  unfold Better twelve; omega
theorem twelve_N : N twelve := by
  intro z y hy
  refine ⟨(y.1 + 1, 0), 1, by left; simp, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨b, rfl⟩ := card_eq_one.1 hB
  have hb := hw b (mem_singleton_self b)
  unfold twelve; simp only [stat_add, stat_single, stat_lives, Nat.cast_one, one_mul]; u; cases!
theorem twelve_Q : Q twelve := by
  refine ⟨(1, 0), small 3, by simp [le, small], by simp [lt, small], fun n hn B hc hw => ?_⟩
  obtain ⟨h1, h2⟩ := flatF B 1 3 hw
  have : (0 : ℤ) < n := by exact_mod_cast hn
  unfold twelve; simp only [stat_lives, h1, h2, deep, big, fine]; norm_num; omega
theorem twelve_V : V twelve := by
  refine ⟨(1, 0), small 3, 1, small (-1), by simp [le, small], by simp [lt, small], one_pos, by simp [lt, small], fun n hn B hc hw => ?_⟩
  obtain ⟨h1, h2⟩ := flatF B 1 3 hw
  have : (0 : ℤ) < n := by exact_mod_cast hn
  unfold twelve; simp only [stat_add, stat_lives, h1, h2, deep, big, fine, small]; norm_num; omega
theorem twelve_O : O twelve := by
  refine ⟨(-1, 0), by simp [lt, small], fun X Y hY => ?_⟩
  obtain ⟨h1, _, _⟩ := goodF Y hY
  unfold twelve; simp only [stat_add, stat_single, h1, deep]; norm_num
theorem twelve_W : W twelve := by
  refine ⟨(-1, 0), small (-3), by simp [le, small], by simp [lt, small], fun n hn B hc hw => ?_⟩
  obtain ⟨h1, _⟩ := flatF B (-3) (-1) hw
  have : (0 : ℤ) < n := by exact_mod_cast hn
  unfold twelve; simp only [stat_lives, h1, deep]; norm_num; omega
theorem twelve_X : X twelve := by
  refine ⟨(1, 0), by simp [lt, small], fun r0 => ⟨r0 + 1, by omega, ?_⟩⟩
  unfold Better twelve; simp only [stat_lives, stat_zero, deep, big, fine]; norm_num; omega

/-- **With infinitely better lives on the scale, one ranking keeps every principle except U**, in the strict readings. -/
theorem twelve_kept : Ranking twelve ∧ S twelve ∧ P twelve ∧ E twelve ∧ N twelve ∧ M twelve ∧ B twelve ∧ D twelve ∧
    Q twelve ∧ V twelve ∧ O twelve ∧ W twelve ∧ X twelve :=
  ⟨twelve_ranking, twelve_S, twelve_P, twelve_E, twelve_N, twelve_M, twelve_B, twelve_D, twelve_Q, twelve_V, twelve_O, twelve_W, twelve_X⟩

/-- Something still has to go: U and X clash on any scale. -/
theorem still_one {R : World → World → Prop} (hR : Ranking R) (hU : U R) (hX : X R) : False := by
  obtain ⟨y, hy, h⟩ := hX
  obtain ⟨r, _, h⟩ := h 0
  have key : ∀ n : ℕ, R 0 (lives n y) := by
    intro n
    induction n with
    | zero => exact (hR.complete 0 0).elim id id
    | succ n ih =>
      have h1 := hU (lives n y) y hy
      have e : ({y} : World) + lives n y = lives (n + 1) y := by rw [lives, lives, replicate_succ, singleton_add]
      rw [e] at h1; exact hR.trans _ _ _ ih h1
  exact h.2 (key r)

end MoralMap.Scale
