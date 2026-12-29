import MoralMap.Map

/-! # The map does not depend on which population size the conclusions are read at

Q, V and W ask for one world size at which a conclusion is avoided. The strict readings below ask for every size,
compared with every barely good (or mildly bad) world at least as large. Each theory that keeps Q, V or W keeps the
strict reading, so the map is unchanged. -/

namespace MoralMap
open Multiset Principle

def QualityAll (R : Pop → Pop → Prop) : Prop := ∃ u y : ℤ, 3 ≤ y ∧ y < u ∧ ∀ n : ℕ, 0 < n →
  ∀ B : Pop, n ≤ card B → Within 1 y B → R (lives n u) B
def VeryQualityAll (R : Pop → Pop → Prop) : Prop := ∃ (u y : ℤ) (m : ℕ) (x : ℤ), 3 ≤ y ∧ y < u ∧ 0 < m ∧ x < 0 ∧ ∀ n : ℕ, 0 < n →
  ∀ B : Pop, n ≤ card B → Within 1 y B → R (lives n u) (B + lives m x)
def ReverseQualityAll (R : Pop → Pop → Prop) : Prop := ∃ u y : ℤ, y ≤ -3 ∧ u < y ∧ ∀ n : ℕ, 0 < n →
  ∀ B : Pop, n ≤ card B → Within y (-1) B → R B (lives n u)

theorem QualityAll.one {R} (h : QualityAll R) : Quality R := by
  obtain ⟨u, y, h1, h2, h⟩ := h; exact ⟨1, u, y, h1, h2, one_pos, fun B hB hw => h 1 one_pos B (card_pos.2 hB) hw⟩
theorem VeryQualityAll.one {R} (h : VeryQualityAll R) : VeryQuality R := by
  obtain ⟨u, y, m, x, h1, h2, h3, h4, h⟩ := h
  exact ⟨1, u, y, m, x, h1, h2, one_pos, h3, h4, fun B hB hw => h 1 one_pos B (card_pos.2 hB) hw⟩
theorem ReverseQualityAll.one {R} (h : ReverseQualityAll R) : ReverseQuality R := by
  obtain ⟨u, y, h1, h2, h⟩ := h; exact ⟨1, u, y, h1, h2, one_pos, fun B hB hw => h 1 one_pos B (card_pos.2 hB) hw⟩

/-- The strict readings; the other ten principles are unchanged. -/
def HoldsAll : Principle → (Pop → Pop → Prop) → Prop
  | Q => QualityAll | V => VeryQualityAll | W => ReverseQualityAll | p => Holds p

macro "wrap" : tactic => `(tactic| (
  unfold lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true])
  (try simp only [stat_add, stat_single, stat_lives, stat_zero, Nat.cast_one, one_mul]); (try unf); first | fin | (norm_num; done) | (norm_num; fin) | (norm_num; omega)))

theorem T1_V' : VeryQualityAll T1 := by
  refine ⟨4, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T1; wrap

theorem T1_W' : ReverseQualityAll T1 := by
  refine ⟨-4, -3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := mildFacts B hw
  have hs := stat_size B
  unfold T1; wrap

theorem T2_Q' : QualityAll T2 := by
  refine ⟨4, 3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T2; wrap

theorem T2_V' : VeryQualityAll T2 := by
  refine ⟨4, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T2; wrap

theorem T2_W' : ReverseQualityAll T2 := by
  refine ⟨-4, -3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := mildFacts B hw
  have hs := stat_size B
  unfold T2; wrap

theorem T3_Q' : QualityAll T3 := by
  refine ⟨4, 3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T3; wrap

theorem T3_V' : VeryQualityAll T3 := by
  refine ⟨4, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T3; wrap

theorem T3_W' : ReverseQualityAll T3 := by
  refine ⟨-4, -3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := mildFacts B hw
  have hs := stat_size B
  unfold T3; wrap

theorem T4_Q' : QualityAll T4 := by
  refine ⟨5, 3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T4; wrap

theorem T4_V' : VeryQualityAll T4 := by
  refine ⟨5, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T4; wrap

theorem T4_W' : ReverseQualityAll T4 := by
  refine ⟨-4, -3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := mildFacts B hw
  have hs := stat_size B
  unfold T4; wrap

theorem T5_Q' : QualityAll T5 := by
  refine ⟨4, 3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T5; wrap

theorem T5_V' : VeryQualityAll T5 := by
  refine ⟨4, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T5; wrap

theorem T5_W' : ReverseQualityAll T5 := by
  refine ⟨-4, -3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := mildFacts B hw
  have hs := stat_size B
  unfold T5; wrap

theorem T6_Q' : QualityAll T6 := by
  refine ⟨4, 3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T6; wrap

theorem T6_V' : VeryQualityAll T6 := by
  refine ⟨4, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T6; wrap

theorem T7_V' : VeryQualityAll T7 := by
  refine ⟨4, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T7; wrap

theorem T7_W' : ReverseQualityAll T7 := by
  refine ⟨-4, -3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := mildFacts B hw
  have hs := stat_size B
  unfold T7; wrap

theorem T8_Q' : QualityAll T8 := by
  refine ⟨4, 3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T8; wrap

theorem T8_V' : VeryQualityAll T8 := by
  refine ⟨4, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T8; wrap

theorem T8_W' : ReverseQualityAll T8 := by
  refine ⟨-4, -3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := mildFacts B hw
  have hs := stat_size B
  unfold T8; wrap

theorem T9_Q' : QualityAll T9 := by
  refine ⟨4, 3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  simp [T9, lex4]

theorem T9_V' : VeryQualityAll T9 := by
  refine ⟨4, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  simp [T9, lex4]

theorem T9_W' : ReverseQualityAll T9 := by
  refine ⟨-4, -3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := mildFacts B hw
  have hs := stat_size B
  simp [T9, lex4]

theorem T10_Q' : QualityAll T10 := by
  refine ⟨5, 3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T10; wrap

theorem T10_V' : VeryQualityAll T10 := by
  refine ⟨5, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T10; wrap

theorem T11_Q' : QualityAll T11 := by
  refine ⟨4, 3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  obtain ⟨b, hb⟩ := exists_mem_of_ne_zero hB
  have ht := top_eq_zero hb (by have := hw b hb; omega)
  have ht' := top_lives (n := n) (x := 4) hn (by norm_num)
  unfold T11; wrap

theorem T11_V' : VeryQualityAll T11 := by
  refine ⟨4, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  obtain ⟨b, hb⟩ := exists_mem_of_ne_zero hB
  have ht := top_eq_zero (X := B + lives 1 (-4)) (w := b) (by simp [hb]) (by have := hw b hb; omega)
  have ht' := top_lives (n := n) (x := 4) hn (by norm_num)
  unfold T11; wrap

theorem T11_W' : ReverseQualityAll T11 := by
  refine ⟨-4, -3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := mildFacts B hw
  have hs := stat_size B
  have ht := top_eq_zero (X := lives n (-4)) (w := -4) (mem_replicate.2 ⟨by omega, rfl⟩) (by norm_num)
  have ht' := top_01 B
  unfold T11; wrap

theorem T13_Q' : QualityAll T13 := by
  refine ⟨4, 3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T13; wrap

theorem T13_V' : VeryQualityAll T13 := by
  refine ⟨4, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T13; wrap

theorem T13_W' : ReverseQualityAll T13 := by
  refine ⟨-4, -3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := mildFacts B hw
  have hs := stat_size B
  unfold T13; wrap

theorem T14_Q' : QualityAll T14 := by
  refine ⟨4, 3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T14; wrap

theorem T14_V' : VeryQualityAll T14 := by
  refine ⟨4, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  unfold T14; wrap

theorem T14_W' : ReverseQualityAll T14 := by
  refine ⟨-4, -3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := mildFacts B hw
  have hs := stat_size B
  unfold T14; wrap

theorem T15_Q' : QualityAll T15 := by
  refine ⟨4, 3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  obtain ⟨b, hb⟩ := exists_mem_of_ne_zero hB
  have ht := top_eq_zero hb (by have := hw b hb; omega)
  have ht' := top_lives (n := n) (x := 4) hn (by norm_num)
  unfold T15 lex4; beta_reduce; simp only [ht]; simp [ht']

theorem T15_V' : VeryQualityAll T15 := by
  refine ⟨4, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hc hw => ?_⟩
  have hB : B ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  obtain ⟨b, hb⟩ := exists_mem_of_ne_zero hB
  have ht := top_eq_zero (X := B + lives 1 (-4)) (w := b) (by simp [hb]) (by have := hw b hb; omega)
  have ht' := top_lives (n := n) (x := 4) hn (by norm_num)
  unfold T15 lex4; beta_reduce; simp only [ht]; simp [ht']

theorem T15_W' : ReverseQualityAll T15 := by
  refine ⟨-4, -3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := mildFacts B hw
  have hs := stat_size B
  have ht := top_eq_zero (X := lives n (-4)) (w := -4) (mem_replicate.2 ⟨by omega, rfl⟩) (by norm_num)
  have ht' := top_01 B
  unfold T15 lex4; beta_reduce; simp only [ht]; rcases ht' with h | h <;> simp [h]

theorem T16_W' : ReverseQualityAll T16 := by
  refine ⟨-4, -3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := mildFacts B hw
  have hs := stat_size B
  unfold T16; wrap

theorem theory_sound_all : ∀ k ∈ kept, ∃ R, Ranking R ∧ ∀ p ∈ k, HoldsAll p R := by
  intro k hk
  simp only [kept, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨T1, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T1_S, T1_P, T1_E, T1_M, T1_B, T1_D, T1_V', T1_O, T1_W', T1_X]
  · refine ⟨T2, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T2_S, T2_P, T2_N, T2_M, T2_B, T2_D, T2_Q', T2_V', T2_W', T2_X]
  · refine ⟨T3, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T3_S, T3_P, T3_E, T3_B, T3_D, T3_Q', T3_V', T3_U, T3_O, T3_W']
  · refine ⟨T4, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T4_S, T4_P, T4_E, T4_B, T4_D, T4_Q', T4_V', T4_O, T4_W', T4_X]
  · refine ⟨T5, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T5_S, T5_P, T5_M, T5_B, T5_D, T5_Q', T5_V', T5_O, T5_W', T5_X]
  · refine ⟨T6, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T6_S, T6_P, T6_E, T6_N, T6_B, T6_Q', T6_V', T6_U, T6_O]
  · refine ⟨T7, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T7_P, T7_E, T7_N, T7_M, T7_B, T7_D, T7_V', T7_W', T7_X]
  · refine ⟨T8, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T8_S, T8_M, T8_B, T8_D, T8_Q', T8_V', T8_U, T8_O, T8_W']
  · refine ⟨T9, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T9_S, T9_N, T9_M, T9_D, T9_Q', T9_V', T9_U, T9_O, T9_W']
  · refine ⟨T10, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T10_S, T10_P, T10_E, T10_N, T10_B, T10_Q', T10_V', T10_O, T10_X]
  · refine ⟨T11, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T11_P, T11_E, T11_N, T11_B, T11_D, T11_Q', T11_V', T11_W', T11_X]
  · refine ⟨T12, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T12_S, T12_P, T12_E, T12_N, T12_M, T12_B, T12_D, T12_X]
  · refine ⟨T13, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T13_S, T13_N, T13_B, T13_Q', T13_V', T13_U, T13_O, T13_W']
  · refine ⟨T14, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T14_S, T14_N, T14_B, T14_Q', T14_V', T14_O, T14_W', T14_X]
  · refine ⟨T15, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T15_N, T15_D, T15_Q', T15_V', T15_O, T15_W', T15_X]
  · refine ⟨T16, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T16_S, T16_P, T16_E, T16_N, T16_M, T16_W', T16_X]

theorem HoldsAll.holds {R} {p : Principle} (h : HoldsAll p R) : Holds p R := by
  cases p
  case Q => exact QualityAll.one h
  case V => exact VeryQualityAll.one h
  case W => exact ReverseQualityAll.one h
  all_goals exact h

/-- **Same map under the strict readings.** -/
theorem ranking_map_all (s : Principle → Prop) :
    (∃ R, Ranking R ∧ ∀ p, s p → HoldsAll p R) ↔ ∀ c ∈ clashes, ∃ p ∈ c, ¬ s p := by
  constructor
  · rintro ⟨R, hR, h⟩; exact (ranking_map s).1 ⟨R, hR, fun p hp => (h p hp).holds⟩
  · intro h
    rcases settled s with ⟨c, hc, hs⟩ | ⟨k, hk, hs⟩
    · obtain ⟨p, hp, hn⟩ := h c hc; exact absurd (hs p hp) hn
    · obtain ⟨R, hR, hR'⟩ := theory_sound_all k hk; exact ⟨R, hR, fun p hp => hR' p (hs p hp)⟩

end MoralMap
