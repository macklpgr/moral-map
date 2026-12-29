import MoralMap.Clashes
import MoralMap.Models
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! # Arrhenius's sixth theorem, repaired, and with nothing to spare -/

namespace MoralMap
open Multiset

variable (R : Pop → Pop → Prop)

/-- Egalitarian Dominance (non-empty populations). -/
def EgalitarianDominance : Prop := ∀ (n : ℕ) (x : ℤ) (B : Pop), 0 < n → card B = n → (∀ w ∈ B, w < x) → Better R (lives n x) B

/-- Non-Elitism. -/
def NonElitism : Prop := ∀ x y : ℤ, y < x - 1 → ∃ n : ℕ, 0 < n ∧ ∀ D : Pop, Within y x D →
  R (lives (n + 1) (x - 1) + D) ({x} + lives n y + D)

/-- Weak Non-Sadism. -/
def WeakNonSadism : Prop := ∃ (x : ℤ) (n : ℕ), x < 0 ∧ 0 < n ∧ ∀ y : ℤ, 0 < y → ∀ (k : ℕ) (C : Pop),
  R (lives k y + C) (lives n x + C)

/-- Weak Quality Addition as published: the bad lives may depend on the background world `X`. -/
def WeakQualityAddition : Prop := ∀ X : Pop, ∃ (x : ℤ) (m : ℕ) (u y : ℤ) (n : ℕ), x < 0 ∧ 0 < m ∧ 3 ≤ y ∧ y < u ∧ 0 < n ∧
  ∀ z, u ≤ z → ∀ B : Pop, Within 1 y B → R (lives n z + X) (B + lives m x + X)

/-- The repaired condition: the bad lives are fixed first. -/
def StrongQualityAddition : Prop := ∃ (x : ℤ) (m : ℕ), x < 0 ∧ 0 < m ∧ ∀ X : Pop, ∃ (u y : ℤ) (n : ℕ), 3 ≤ y ∧ y < u ∧ 0 < n ∧
  ∀ z, u ≤ z → ∀ B : Pop, Within 1 y B → R (lives n z + X) (B + lives m x + X)

/-- Weaker still: the repaired condition only for background worlds with nobody badly off. -/
def GoodQualityAddition : Prop := ∃ (x : ℤ) (m : ℕ), x < 0 ∧ 0 < m ∧ ∀ X : Pop, Good X → ∃ (u y : ℤ) (n : ℕ), 3 ≤ y ∧ y < u ∧ 0 < n ∧
  ∀ z, u ≤ z → ∀ B : Pop, Within 1 y B → R (lives n z + X) (B + lives m x + X)

variable {R}

theorem StrongQualityAddition.good (h : StrongQualityAddition R) : GoodQualityAddition R := by
  obtain ⟨x, m, hx, hm, h⟩ := h; exact ⟨x, m, hx, hm, fun X _ => h X⟩

theorem strong_implies_weak (h : StrongQualityAddition R) : WeakQualityAddition R := by
  obtain ⟨x, m, hx, hm, h⟩ := h
  intro X; obtain ⟨u, y, n, h1, h2, h3, h4⟩ := h X; exact ⟨x, m, u, y, n, hx, hm, h1, h2, h3, h4⟩

/-- Condition β: enough people at level 1 can absorb any good lives into a world where everybody is at 1 or 2. -/
theorem absorb (hr : Reflexive' R) (ht : Transitive' R) (hNE : NonElitism R) (d : ℕ) :
    ∀ (c : ℕ) (H : Pop), Within 1 (2 + d) H → count (2 + (d : ℤ)) H = c → ∃ N0 : ℕ, ∀ N, N0 ≤ N →
      ∃ L : Pop, Within 1 2 L ∧ card L = card H + N ∧ R L (H + lives N 1) := by
  induction d with
  | zero =>
    intro c H hH _
    refine ⟨0, fun N _ => ⟨H + lives N 1, ?_, by simp, hr _⟩⟩
    intro w hw; rcases mem_add.1 hw with hw | hw
    · have := hH w hw; push_cast at this; omega
    · rw [eq_of_mem_replicate hw]; omega
  | succ d ih =>
    intro c
    induction c with
    | zero =>
      intro H hH hc
      refine ih _ H (fun w hw => ?_) rfl
      have h1 := hH w hw
      have h2 : w ≠ 2 + ((d + 1 : ℕ) : ℤ) := by
        rintro rfl; have := count_pos.2 hw; omega
      push_cast at h1 h2; constructor <;> omega
    | succ c ihc =>
      intro H hH hc
      set t : ℤ := 2 + ((d + 1 : ℕ) : ℤ) with htdef
      have hmem : t ∈ H := count_pos.1 (by omega)
      obtain ⟨H', rfl⟩ := exists_cons_of_mem hmem
      obtain ⟨n, hn, hne⟩ := hNE t 1 (by rw [htdef]; push_cast; omega)
      have hH' : Within 1 t H' := fun w hw => hH w (mem_cons_of_mem hw)
      have hcount : count t (lives (n + 1) (t - 1) + H') = c := by
        rw [count_add, count_replicate, if_neg (by omega)]
        simp only [count_cons_self] at hc; omega
      obtain ⟨N0, h0⟩ := ihc (lives (n + 1) (t - 1) + H') (by
        intro w hw; rcases mem_add.1 hw with hw | hw
        · rw [eq_of_mem_replicate hw]; exact ⟨by omega, by omega⟩
        · exact hH' w hw) hcount
      refine ⟨N0 + n, fun N hN => ?_⟩
      obtain ⟨L, hL, hcard, hR⟩ := h0 (N - n) (by omega)
      refine ⟨L, hL, ?_, ?_⟩
      · rw [hcard]; simp only [lives, card_add, card_replicate, card_cons]; omega
      · have h3 := hne (H' + lives (N - n) 1) (by
          intro w hw; rcases mem_add.1 hw with hw | hw
          · exact hH' w hw
          · rw [eq_of_mem_replicate hw]; exact ⟨by omega, by omega⟩)
        have e1 : lives (n + 1) (t - 1) + (H' + lives (N - n) 1) = lives (n + 1) (t - 1) + H' + lives (N - n) 1 := by abel
        have e2 : {t} + lives n 1 + (H' + lives (N - n) 1) = t ::ₘ H' + lives N 1 := by
          have : N = n + (N - n) := by omega
          conv_rhs => rw [this]
          rw [← singleton_add]; simp only [lives, replicate_add]; abel
        rw [e1, e2] at h3; exact ht _ _ _ hR h3

/-- **The repaired sixth theorem.** No reflexive and transitive comparison satisfies all five conditions.
Completeness is not needed, and the quality condition is only needed for background worlds with nobody badly off. -/
theorem sixth_repaired (hr : Reflexive' R) (ht : Transitive' R) (hED : EgalitarianDominance R) (hGP : Priority R)
    (hNE : NonElitism R) (hNS : WeakNonSadism R) (hQ : GoodQualityAddition R) : False := by
  obtain ⟨x', n', hx', hn', hns⟩ := hNS
  obtain ⟨x0, m0, hx0, hm0, hq⟩ := hQ
  obtain ⟨u1, p1, hu1, l1⟩ := lift hr ht hGP n' x' 3 (by omega)
  obtain ⟨u2, p2, hu2, l2⟩ := lift hr ht hGP m0 x0 3 (by omega)
  have g : ∀ (k : ℕ) (x : ℤ), 0 < x → Good (lives k x) := fun k x hx => good_lives hx
  obtain ⟨u3, y3, n3, hy3, hyu3, hn3, hq3⟩ := hq (lives p2 u2 + (lives p1 3 + lives n' 3)) (by
    intro w hw
    rcases mem_add.1 hw with hw | hw
    · exact g _ _ (by omega) w hw
    · rcases mem_add.1 hw with hw | hw <;> exact g _ _ (by norm_num) w hw)
  set H : Pop := lives p1 u1 + (lives n3 u3 + lives p2 u2) with hHdef
  obtain ⟨d, hd⟩ : ∃ d : ℕ, Within 1 (2 + d) H := by
    refine ⟨(u1 + u2 + u3).toNat, fun w hw => ?_⟩
    have : ((u1 + u2 + u3).toNat : ℤ) = u1 + u2 + u3 := by omega
    rcases mem_add.1 hw with hw | hw
    · rw [eq_of_mem_replicate hw]; omega
    · rcases mem_add.1 hw with hw | hw <;> rw [eq_of_mem_replicate hw] <;> omega
  obtain ⟨N0, hab⟩ := absorb hr ht hNE d _ H hd rfl
  obtain ⟨L, hL, hLc, s1⟩ := hab (N0 + m0 + n') (by omega)
  have s2 := hns 1 one_pos (N0 + m0 + n') H
  have s3 := l1 u1 le_rfl (lives n3 u3 + lives p2 u2)
  have s4 := hq3 u3 le_rfl (lives (n3 + N0) 3) (within_lives (by norm_num) hy3)
  have s5 := l2 u2 le_rfl (lives (n3 + N0) 3 + (lives p1 3 + lives n' 3))
  have s6 := hED (card L) 3 L (by rw [hLc]; omega) rfl (fun w hw => by have := hL w hw; omega)
  have e1 : lives (N0 + m0 + n') 1 + H = H + lives (N0 + m0 + n') 1 := by abel
  have e2 : lives n' x' + H = lives p1 u1 + lives n' x' + (lives n3 u3 + lives p2 u2) := by rw [hHdef]; abel
  have e3 : lives p1 3 + lives n' 3 + (lives n3 u3 + lives p2 u2) = lives n3 u3 + (lives p2 u2 + (lives p1 3 + lives n' 3)) := by abel
  have e4 : lives (n3 + N0) 3 + lives m0 x0 + (lives p2 u2 + (lives p1 3 + lives n' 3))
      = lives p2 u2 + lives m0 x0 + (lives (n3 + N0) 3 + (lives p1 3 + lives n' 3)) := by abel
  have e5 : lives p2 3 + lives m0 3 + (lives (n3 + N0) 3 + (lives p1 3 + lives n' 3)) = lives (card L) 3 := by
    rw [hLc, hHdef]; simp only [lives, ← replicate_add, card_add, card_replicate]; congr 1; omega
  rw [e1, e2] at s2; rw [e3] at s3; rw [e4] at s4; rw [e5] at s5
  exact s6.2 (ht _ _ _ s1 (ht _ _ _ s2 (ht _ _ _ s3 (ht _ _ _ s4 s5))))

/-- **The price of escape.** Keep the other four and, for any amount of suffering, there is a world with nobody badly
off to which no number of superb lives is always as good an addition as that suffering plus barely good lives. -/
theorem price_of_escape (hr : Reflexive' R) (ht : Transitive' R) (hED : EgalitarianDominance R) (hGP : Priority R)
    (hNE : NonElitism R) (hNS : WeakNonSadism R) (x : ℤ) (m : ℕ) (hx : x < 0) (hm : 0 < m) :
    ∃ X : Pop, Good X ∧ ∀ (u y : ℤ) (n : ℕ), 3 ≤ y → y < u → 0 < n →
      ∃ z, u ≤ z ∧ ∃ B : Pop, Within 1 y B ∧ ¬ R (lives n z + X) (B + lives m x + X) := by
  by_contra hcon; push_neg at hcon
  exact sixth_repaired hr ht hED hGP hNE hNS ⟨x, m, hx, hm, fun X hX => by
    obtain ⟨u, y, n, h1, h2, h3, h4⟩ := hcon X hX; exact ⟨u, y, n, h1, h2, h3, h4⟩⟩

/-! ## Nothing to spare: drop any one of the five and the rest hold together -/

/-- The five conditions, numbered. -/
def Five (i : Fin 5) (R : Pop → Pop → Prop) : Prop :=
  match i with
  | 0 => EgalitarianDominance R | 1 => Priority R | 2 => NonElitism R | 3 => WeakNonSadism R | 4 => StrongQualityAddition R

theorem below_sum (x : ℤ) (n : ℕ) (hn : 0 < n) (B : Pop) (h : card B = n) (hB : ∀ w ∈ B, w < x) : B.sum < n * x := by
  have key : ∀ B : Pop, (∀ w ∈ B, w < x) → B.sum ≤ card B * (x - 1) := by
    intro B
    induction B using Multiset.induction_on with
    | empty => simp
    | cons a B ih =>
      intro hB
      have h1 := ih (fun w hw => hB w (mem_cons_of_mem hw)); have h2 := hB a (mem_cons_self a B)
      simp only [sum_cons, card_cons]; push_cast; nlinarith
  have h1 := key B hB; rw [h] at h1
  have : (0 : ℤ) < n := by exact_mod_cast hn
  nlinarith

theorem below_exc (x : ℤ) (n : ℕ) (B : Pop) (h : card B = n) (hB : ∀ w ∈ B, w < x) : stat fexc B ≤ stat fexc (lives n x) := by
  rw [stat_lives, ← h]; clear h
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih =>
    have h1 := ih (fun w hw => hB w (mem_cons_of_mem hw)); have h2 := hB a (mem_cons_self a B)
    simp only [stat_cons, card_cons]; push_cast
    have h3 : fexc a ≤ fexc x := by simp only [fexc]; split <;> split <;> omega
    nlinarith

/-- The five comparisons: everything ties; suffering first; excellence first; critical level 4; total. -/
def spare (i : Fin 5) : Pop → Pop → Prop :=
  match i with
  | 0 => lex4 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  | 1 => lex4 (stat fsuf) (stat ftot) (stat ftot) (stat ftot)
  | 2 => lex4 (stat fexc) (stat ftot) (stat ftot) (stat ftot)
  | 3 => lex4 (fun X => stat ftot X - 4 * stat fsize X) (stat ftot) (stat ftot) (stat ftot)
  | 4 => lex4 (stat ftot) (stat ftot) (stat ftot) (stat ftot)

theorem sixth_nothing_to_spare (i j : Fin 5) (hij : i ≠ j) :
    Transitive' (spare i) ∧ Complete' (spare i) ∧ Five j (spare i) := by
  refine ⟨?_, ?_, ?_⟩
  · fin_cases i <;> exact lex4_trans _ _ _ _
  · fin_cases i <;> exact lex4_complete _ _ _ _
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
  -- everything ties
  · exact fun z => ⟨4, 3, 1, le_rfl, by norm_num, one_pos, fun x _ B _ _ F => by simp [spare, lex4]⟩
  · exact fun x y _ => ⟨1, one_pos, fun D _ => by simp [spare, lex4]⟩
  · exact ⟨-1, 1, by norm_num, one_pos, fun y _ k C => by simp [spare, lex4]⟩
  · exact ⟨-1, 1, by norm_num, one_pos, fun X => ⟨4, 3, 1, le_rfl, by norm_num, one_pos, fun z _ B _ => by simp [spare, lex4]⟩⟩
  -- suffering first
  · intro n x B hn hB h
    obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hB (below_sum x n hn B hB h)
    show Better (lex4 _ _ _ _) _ _; unfold Better lex4; omega
  · intro x y hxy; refine ⟨1, one_pos, fun D _ => ?_⟩
    show lex4 _ _ _ _ _ _; unfold lex4; simp only [stat_add, stat_lives, stat_single]; push_cast; unf; fin
  · refine ⟨-1, 1, by norm_num, one_pos, fun y hy k C => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := goodFacts (lives k y) (good_lives hy)
    show lex4 _ _ _ _ _ _; unfold lex4
    have : stat fsuf (lives 1 (-1)) = -1 := by simp [fsuf]
    simp only [stat_add]; omega
  · refine ⟨-1, 1, by norm_num, one_pos, fun X => ⟨4, 3, 1, le_rfl, by norm_num, one_pos, fun z hz B hB => ?_⟩⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hB
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := goodFacts (lives 1 z) (good_lives (by omega))
    have : stat fsuf (lives 1 (-1)) = -1 := by simp [fsuf]
    show lex4 _ _ _ _ _ _; unfold lex4; simp only [stat_add]; omega
  -- excellence first
  · intro n x B hn hB h
    obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hB (below_sum x n hn B hB h)
    have := below_exc x n B hB h
    show Better (lex4 _ _ _ _) _ _; unfold Better lex4; omega
  · intro z; refine ⟨5, 3, 1, le_rfl, by norm_num, one_pos, fun x hx B hB hw F => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
    have hs := stat_size B; rw [hB] at hs
    show lex4 _ _ _ _ _ _; unfold lex4; simp only [stat_add, stat_lives, stat_single, Nat.cast_one, one_mul]; unf; fin
  · refine ⟨-1, 1, by norm_num, one_pos, fun y hy k C => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := goodFacts (lives k y) (good_lives hy)
    have : stat fexc (lives 1 (-1)) = 0 := by simp [fexc]
    have : stat ftot (lives 1 (-1)) = -1 := by simp [ftot]
    show lex4 _ _ _ _ _ _; unfold lex4; simp only [stat_add]; omega
  · refine ⟨-1, 1, by norm_num, one_pos, fun X => ⟨4, 3, 1, le_rfl, by norm_num, one_pos, fun z hz B hB => ?_⟩⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hB
    have : stat fexc (lives 1 (-1)) = 0 := by simp [fexc]
    have : 1 ≤ stat fexc (lives 1 z) := by simp [fexc]; split <;> omega
    show lex4 _ _ _ _ _ _; unfold lex4; simp only [stat_add]; omega
  -- critical level 4
  · intro n x B hn hB h
    obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hB (below_sum x n hn B hB h)
    show Better (lex4 (fun X => stat ftot X - 4 * stat fsize X) (stat ftot) (stat ftot) (stat ftot)) _ _; unfold Better lex4; beta_reduce; omega
  · intro z; refine ⟨5, 3, 1, le_rfl, by norm_num, one_pos, fun x hx B hB hw F => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
    have hs := stat_size B; rw [hB] at hs
    show lex4 (fun X => stat ftot X - 4 * stat fsize X) (stat ftot) (stat ftot) (stat ftot) _ _; unfold lex4; beta_reduce; simp only [stat_add, stat_lives, stat_single, Nat.cast_one, one_mul]; unf; fin
  · intro x y hxy; refine ⟨1, one_pos, fun D _ => ?_⟩
    show lex4 (fun X => stat ftot X - 4 * stat fsize X) (stat ftot) (stat ftot) (stat ftot) _ _; unfold lex4; beta_reduce; simp only [stat_add, stat_lives, stat_single]; push_cast; unf; fin
  · refine ⟨-1, 1, by norm_num, one_pos, fun X => ⟨5, 3, 1, le_rfl, by norm_num, one_pos, fun z hz B hB => ?_⟩⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hB
    show lex4 (fun X => stat ftot X - 4 * stat fsize X) (stat ftot) (stat ftot) (stat ftot) _ _; unfold lex4; beta_reduce; simp only [stat_add, stat_lives, stat_single, Nat.cast_one, one_mul]; unf; fin
  -- total
  · intro n x B hn hB h
    obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hB (below_sum x n hn B hB h)
    show Better (lex4 _ _ _ _) _ _; unfold Better lex4; omega
  · intro z; refine ⟨5, 3, 1, le_rfl, by norm_num, one_pos, fun x hx B hB hw F => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
    have hs := stat_size B; rw [hB] at hs
    show lex4 _ _ _ _ _ _; unfold lex4; simp only [stat_add, stat_lives, stat_single, Nat.cast_one, one_mul]; unf; fin
  · intro x y hxy; refine ⟨1, one_pos, fun D _ => ?_⟩
    show lex4 _ _ _ _ _ _; unfold lex4; simp only [stat_add, stat_lives, stat_single]; push_cast; unf; fin
  · refine ⟨-1, 1, by norm_num, one_pos, fun y hy k C => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := goodFacts (lives k y) (good_lives hy)
    have : stat ftot (lives 1 (-1)) = -1 := by simp [ftot]
    show lex4 _ _ _ _ _ _; unfold lex4; simp only [stat_add]; omega

end MoralMap
