import MoralMap.Models

/-! # The sixteen theories, and what each keeps -/

namespace MoralMap
open Multiset

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-- Relieve terrible lives first, then add up. -/
noncomputable def T1 : Pop → Pop → Prop := lex4 (stat fter) (stat ftot) (fun _ => 0) (fun _ => 0)
theorem T1_S : Separable T1 := by
  intro X Y Z; unfold T1 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T1_P : Pareto T1 := by
  intro X Y h hne
  obtain ⟨_, _, _, _, _, _, _, h8⟩ := relFacts X Y h
  have h9 := h8.resolve_left hne
  unfold Better T1 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T1_E : Equality T1 := by
  intro n x B hn h
  obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hn h
  unfold Better T1 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T1_M : MereAddition T1 := by
  intro X x hx
  unfold T1 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T1_B : BadAddition T1 := by
  intro X x hx
  unfold Better T1 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T1_D : NonSadism T1 := by
  intro X Y Z hY hZ hY0 hZ0
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  obtain ⟨_, _, _, _, _, _, _, _, _, h2⟩ := badFacts Z hZ
  have h3 := h1 hY0; have h4 := h2 hZ0
  unfold T1 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T1_V : VeryQuality T1 := by
  refine ⟨1, 4, 3, 1, -4, le_rfl, by norm_num, one_pos, one_pos, by norm_num, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T1 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T1_O : NoCompensation T1 := by
  refine ⟨-4, by norm_num, fun X Y hY => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  by_cases hY0 : Y = 0
  · subst hY0; unfold T1 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
  · have h2 := h1 hY0; unfold T1 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T1_W : ReverseQuality T1 := by
  refine ⟨1, -4, -3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := mildFacts B hw
  have h2 := h1 hB
  unfold T1 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T1_X : Existence T1 := by
  refine ⟨lives 1 5, by intro w hw; rw [eq_of_mem_replicate hw]; norm_num, ?_⟩
  unfold Better T1 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin

/-- Weigh terrible against excellent lives first, then add up. -/
noncomputable def T2 : Pop → Pop → Prop := lex4 (fun X => stat fexc X + stat fter X) (stat ftot) (fun _ => 0) (fun _ => 0)
theorem T2_S : Separable T2 := by
  intro X Y Z; unfold T2 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T2_P : Pareto T2 := by
  intro X Y h hne
  obtain ⟨_, _, _, _, _, _, _, h8⟩ := relFacts X Y h
  have h9 := h8.resolve_left hne
  unfold Better T2 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T2_N : Priority T2 := by
  intro z; refine ⟨4, 3, 1, le_rfl, by norm_num, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B; rw [hB] at hs
  unfold T2 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T2_M : MereAddition T2 := by
  intro X x hx
  unfold T2 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T2_B : BadAddition T2 := by
  intro X x hx
  unfold Better T2 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T2_D : NonSadism T2 := by
  intro X Y Z hY hZ hY0 hZ0
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  obtain ⟨_, _, _, _, _, _, _, _, _, h2⟩ := badFacts Z hZ
  have h3 := h1 hY0; have h4 := h2 hZ0
  unfold T2 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T2_Q : Quality T2 := by
  refine ⟨1, 4, 3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T2 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T2_V : VeryQuality T2 := by
  refine ⟨1, 4, 3, 1, -4, le_rfl, by norm_num, one_pos, one_pos, by norm_num, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T2 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T2_W : ReverseQuality T2 := by
  refine ⟨1, -4, -3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := mildFacts B hw
  have h2 := h1 hB
  unfold T2 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T2_X : Existence T2 := by
  refine ⟨lives 1 5, by intro w hw; rw [eq_of_mem_replicate hw]; norm_num, ?_⟩
  unfold Better T2 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin

/-- Relieve suffering first, then fewer people, then add up. -/
noncomputable def T3 : Pop → Pop → Prop := lex4 (stat fter) (stat fsuf) (fun X => - stat fsize X) (stat ftot)
theorem T3_S : Separable T3 := by
  intro X Y Z; unfold T3 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T3_P : Pareto T3 := by
  intro X Y h hne
  obtain ⟨_, _, _, _, _, _, _, h8⟩ := relFacts X Y h
  have h9 := h8.resolve_left hne
  unfold Better T3 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T3_E : Equality T3 := by
  intro n x B hn h
  obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hn h
  unfold Better T3 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T3_B : BadAddition T3 := by
  intro X x hx
  unfold Better T3 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T3_D : NonSadism T3 := by
  intro X Y Z hY hZ hY0 hZ0
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  obtain ⟨_, _, _, _, _, _, _, _, _, h2⟩ := badFacts Z hZ
  have h3 := h1 hY0; have h4 := h2 hZ0
  unfold T3 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T3_Q : Quality T3 := by
  refine ⟨1, 4, 3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T3 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T3_V : VeryQuality T3 := by
  refine ⟨1, 4, 3, 1, -4, le_rfl, by norm_num, one_pos, one_pos, by norm_num, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T3 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T3_U : NoGain T3 := by
  intro X x hx
  unfold T3 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T3_O : NoCompensation T3 := by
  refine ⟨-4, by norm_num, fun X Y hY => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  by_cases hY0 : Y = 0
  · subst hY0; unfold T3 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
  · have h2 := h1 hY0; unfold T3 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T3_W : ReverseQuality T3 := by
  refine ⟨1, -4, -3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := mildFacts B hw
  have h2 := h1 hB
  unfold T3 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin

/-- Relieve suffering first, then critical level. -/
noncomputable def T4 : Pop → Pop → Prop := lex4 (stat fter) (stat fsuf) (fun X => stat ftot X - 4 * stat fsize X) (fun _ => 0)
theorem T4_S : Separable T4 := by
  intro X Y Z; unfold T4 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T4_P : Pareto T4 := by
  intro X Y h hne
  obtain ⟨_, _, _, _, _, _, _, h8⟩ := relFacts X Y h
  have h9 := h8.resolve_left hne
  unfold Better T4 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T4_E : Equality T4 := by
  intro n x B hn h
  obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hn h
  unfold Better T4 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T4_B : BadAddition T4 := by
  intro X x hx
  unfold Better T4 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T4_D : NonSadism T4 := by
  intro X Y Z hY hZ hY0 hZ0
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  obtain ⟨_, _, _, _, _, _, _, _, _, h2⟩ := badFacts Z hZ
  have h3 := h1 hY0; have h4 := h2 hZ0
  unfold T4 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T4_Q : Quality T4 := by
  refine ⟨1, 5, 3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T4 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T4_V : VeryQuality T4 := by
  refine ⟨1, 5, 3, 1, -4, le_rfl, by norm_num, one_pos, one_pos, by norm_num, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T4 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T4_O : NoCompensation T4 := by
  refine ⟨-4, by norm_num, fun X Y hY => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  by_cases hY0 : Y = 0
  · subst hY0; unfold T4 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
  · have h2 := h1 hY0; unfold T4 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T4_W : ReverseQuality T4 := by
  refine ⟨1, -4, -3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := mildFacts B hw
  have h2 := h1 hB
  unfold T4 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T4_X : Existence T4 := by
  refine ⟨lives 1 5, by intro w hw; rw [eq_of_mem_replicate hw]; norm_num, ?_⟩
  unfold Better T4 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin

/-- Terrible lives, then excellent lives, then add up. -/
noncomputable def T5 : Pop → Pop → Prop := lex4 (stat fter) (stat fexc) (stat ftot) (fun _ => 0)
theorem T5_S : Separable T5 := by
  intro X Y Z; unfold T5 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T5_P : Pareto T5 := by
  intro X Y h hne
  obtain ⟨_, _, _, _, _, _, _, h8⟩ := relFacts X Y h
  have h9 := h8.resolve_left hne
  unfold Better T5 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T5_M : MereAddition T5 := by
  intro X x hx
  unfold T5 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T5_B : BadAddition T5 := by
  intro X x hx
  unfold Better T5 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T5_D : NonSadism T5 := by
  intro X Y Z hY hZ hY0 hZ0
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  obtain ⟨_, _, _, _, _, _, _, _, _, h2⟩ := badFacts Z hZ
  have h3 := h1 hY0; have h4 := h2 hZ0
  unfold T5 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T5_Q : Quality T5 := by
  refine ⟨1, 4, 3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T5 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T5_V : VeryQuality T5 := by
  refine ⟨1, 4, 3, 1, -4, le_rfl, by norm_num, one_pos, one_pos, by norm_num, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T5 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T5_O : NoCompensation T5 := by
  refine ⟨-4, by norm_num, fun X Y hY => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  by_cases hY0 : Y = 0
  · subst hY0; unfold T5 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
  · have h2 := h1 hY0; unfold T5 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T5_W : ReverseQuality T5 := by
  refine ⟨1, -4, -3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := mildFacts B hw
  have h2 := h1 hB
  unfold T5 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T5_X : Existence T5 := by
  refine ⟨lives 1 5, by intro w hw; rw [eq_of_mem_replicate hw]; norm_num, ?_⟩
  unfold Better T5 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin

/-- Fewer people first, then add up. -/
noncomputable def T6 : Pop → Pop → Prop := lex4 (fun X => - stat fsize X) (stat ftot) (fun _ => 0) (fun _ => 0)
theorem T6_S : Separable T6 := by
  intro X Y Z; unfold T6 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T6_P : Pareto T6 := by
  intro X Y h hne
  obtain ⟨_, _, _, _, _, _, _, h8⟩ := relFacts X Y h
  have h9 := h8.resolve_left hne
  unfold Better T6 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T6_E : Equality T6 := by
  intro n x B hn h
  obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hn h
  unfold Better T6 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T6_N : Priority T6 := by
  intro z; refine ⟨4, 3, 1, le_rfl, by norm_num, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B; rw [hB] at hs
  unfold T6 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T6_B : BadAddition T6 := by
  intro X x hx
  unfold Better T6 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T6_Q : Quality T6 := by
  refine ⟨1, 4, 3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T6 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T6_V : VeryQuality T6 := by
  refine ⟨1, 4, 3, 1, -4, le_rfl, by norm_num, one_pos, one_pos, by norm_num, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T6 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T6_U : NoGain T6 := by
  intro X x hx
  unfold T6 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T6_O : NoCompensation T6 := by
  refine ⟨-4, by norm_num, fun X Y hY => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  by_cases hY0 : Y = 0
  · subst hY0; unfold T6 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
  · have h2 := h1 hY0; unfold T6 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin

/-- Pay off terrible lives with excellent ones, then add up. -/
noncomputable def T7 : Pop → Pop → Prop := lex4 (fun X => - max 0 (stat fdebt X)) (stat ftot) (fun _ => 0) (fun _ => 0)
theorem T7_P : Pareto T7 := by
  intro X Y h hne
  obtain ⟨_, _, _, _, _, _, _, h8⟩ := relFacts X Y h
  have h9 := h8.resolve_left hne
  unfold Better T7 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T7_E : Equality T7 := by
  intro n x B hn h
  obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hn h
  have hd := debtEquality n x B hn h
  unfold Better T7 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T7_N : Priority T7 := by
  intro z; refine ⟨4, 3, 1, le_rfl, by norm_num, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B; rw [hB] at hs
  unfold T7 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T7_M : MereAddition T7 := by
  intro X x hx
  unfold T7 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T7_B : BadAddition T7 := by
  intro X x hx
  unfold Better T7 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T7_D : NonSadism T7 := by
  intro X Y Z hY hZ hY0 hZ0
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  obtain ⟨_, _, _, _, _, _, _, _, _, h2⟩ := badFacts Z hZ
  have h3 := h1 hY0; have h4 := h2 hZ0
  unfold T7 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T7_V : VeryQuality T7 := by
  refine ⟨1, 4, 3, 1, -4, le_rfl, by norm_num, one_pos, one_pos, by norm_num, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T7 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T7_W : ReverseQuality T7 := by
  refine ⟨1, -4, -3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := mildFacts B hw
  have h2 := h1 hB
  unfold T7 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T7_X : Existence T7 := by
  refine ⟨lives 1 5, by intro w hw; rw [eq_of_mem_replicate hw]; norm_num, ?_⟩
  unfold Better T7 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin

/-- Only suffering counts. -/
noncomputable def T8 : Pop → Pop → Prop := lex4 (stat fter) (stat fsuf) (fun _ => 0) (fun _ => 0)
theorem T8_S : Separable T8 := by
  intro X Y Z; unfold T8 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T8_M : MereAddition T8 := by
  intro X x hx
  unfold T8 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T8_B : BadAddition T8 := by
  intro X x hx
  unfold Better T8 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T8_D : NonSadism T8 := by
  intro X Y Z hY hZ hY0 hZ0
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  obtain ⟨_, _, _, _, _, _, _, _, _, h2⟩ := badFacts Z hZ
  have h3 := h1 hY0; have h4 := h2 hZ0
  unfold T8 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T8_Q : Quality T8 := by
  refine ⟨1, 4, 3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T8 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T8_V : VeryQuality T8 := by
  refine ⟨1, 4, 3, 1, -4, le_rfl, by norm_num, one_pos, one_pos, by norm_num, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T8 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T8_U : NoGain T8 := by
  intro X x hx
  unfold T8 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T8_O : NoCompensation T8 := by
  refine ⟨-4, by norm_num, fun X Y hY => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  by_cases hY0 : Y = 0
  · subst hY0; unfold T8 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
  · have h2 := h1 hY0; unfold T8 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T8_W : ReverseQuality T8 := by
  refine ⟨1, -4, -3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := mildFacts B hw
  have h2 := h1 hB
  unfold T8 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin

/-- All worlds are equally good. -/
noncomputable def T9 : Pop → Pop → Prop := lex4 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
theorem T9_S : Separable T9 := by
  intro X Y Z; simp [T9, lex4]
theorem T9_N : Priority T9 := by
  exact fun z => ⟨4, 3, 1, le_rfl, by norm_num, one_pos, fun x _ B _ _ F => by simp [T9, lex4]⟩
theorem T9_M : MereAddition T9 := by
  intro X x _; simp [T9, lex4]
theorem T9_D : NonSadism T9 := by
  intro X Y Z _ _ _ _; simp [T9, lex4]
theorem T9_Q : Quality T9 := by
  exact ⟨1, 4, 3, le_rfl, by norm_num, one_pos, fun B _ _ => by simp [T9, lex4]⟩
theorem T9_V : VeryQuality T9 := by
  exact ⟨1, 4, 3, 1, -4, le_rfl, by norm_num, one_pos, one_pos, by norm_num, fun B _ _ => by simp [T9, lex4]⟩
theorem T9_U : NoGain T9 := by
  intro X x _; simp [T9, lex4]
theorem T9_O : NoCompensation T9 := by
  exact ⟨-4, by norm_num, fun X Y _ => by simp [T9, lex4]⟩
theorem T9_W : ReverseQuality T9 := by
  exact ⟨1, -4, -3, le_rfl, by norm_num, one_pos, fun B _ _ => by simp [T9, lex4]⟩

/-- Close the gap to a flourishing life, then add up. -/
noncomputable def T10 : Pop → Pop → Prop := lex4 (stat fgap) (stat ftot) (fun _ => 0) (fun _ => 0)
theorem T10_S : Separable T10 := by
  intro X Y Z; unfold T10 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T10_P : Pareto T10 := by
  intro X Y h hne
  obtain ⟨_, _, _, _, _, _, _, h8⟩ := relFacts X Y h
  have h9 := h8.resolve_left hne
  unfold Better T10 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T10_E : Equality T10 := by
  intro n x B hn h
  obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hn h
  unfold Better T10 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T10_N : Priority T10 := by
  intro z; refine ⟨4, 3, 1, le_rfl, by norm_num, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B; rw [hB] at hs
  unfold T10 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T10_B : BadAddition T10 := by
  intro X x hx
  unfold Better T10 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T10_Q : Quality T10 := by
  refine ⟨1, 5, 3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T10 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T10_V : VeryQuality T10 := by
  refine ⟨1, 5, 3, 1, -4, le_rfl, by norm_num, one_pos, one_pos, by norm_num, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T10 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T10_O : NoCompensation T10 := by
  refine ⟨-4, by norm_num, fun X Y hY => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  by_cases hY0 : Y = 0
  · subst hY0; unfold T10 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
  · have h2 := h1 hY0; unfold T10 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T10_X : Existence T10 := by
  refine ⟨lives 1 5, by intro w hw; rw [eq_of_mem_replicate hw]; norm_num, ?_⟩
  unfold Better T10 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin

/-- Nobody falls short, then pay off terrible lives, then add up. -/
noncomputable def T11 : Pop → Pop → Prop := lex4 (top) (fun X => - max 0 (stat fdebt X)) (stat ftot) (fun _ => 0)
theorem T11_P : Pareto T11 := by
  intro X Y h hne
  obtain ⟨_, _, _, _, _, _, _, h8⟩ := relFacts X Y h
  have h9 := h8.resolve_left hne
  have ht := top_rel X Y h
  unfold Better T11 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T11_E : Equality T11 := by
  intro n x B hn h
  obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hn h
  have ht := top_equality n x B hn h
  have hd := debtEquality n x B hn h
  unfold Better T11 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T11_N : Priority T11 := by
  intro z; refine ⟨4, 3, 1, le_rfl, by norm_num, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B; rw [hB] at hs
  have hB' : B ≠ 0 := by rintro rfl; simp at hB
  obtain ⟨b, hb⟩ := exists_mem_of_ne_zero hB'
  have ht := top_eq_zero (X := B + {z + 1} + F) (w := b) (by simp [hb]) (by have := hw b hb; omega)
  have ht' := top_01 (lives 1 x + {z} + F)
  unfold T11 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T11_B : BadAddition T11 := by
  intro X x hx
  have ht := top_eq_zero (X := {x} + X) (w := x) (by simp) (by omega)
  have ht' := top_01 X
  unfold Better T11 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T11_D : NonSadism T11 := by
  intro X Y Z hY hZ hY0 hZ0
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  obtain ⟨_, _, _, _, _, _, _, _, _, h2⟩ := badFacts Z hZ
  have h3 := h1 hY0; have h4 := h2 hZ0
  obtain ⟨b, hb⟩ := exists_mem_of_ne_zero hZ0
  have ht := top_eq_zero (X := Z + X) (w := b) (by simp [hb]) (by have := hZ b hb; omega)
  have ht' := top_01 (Y + X)
  unfold T11 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T11_Q : Quality T11 := by
  refine ⟨1, 4, 3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  obtain ⟨b, hb⟩ := exists_mem_of_ne_zero hB
  have ht := top_eq_zero hb (by have := hw b hb; omega)
  have ht' := top_lives (n := 1) (x := 4) one_pos (by norm_num)
  unfold T11 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T11_V : VeryQuality T11 := by
  refine ⟨1, 4, 3, 1, -4, le_rfl, by norm_num, one_pos, one_pos, by norm_num, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  obtain ⟨b, hb⟩ := exists_mem_of_ne_zero hB
  have ht := top_eq_zero (X := B + lives 1 (-4)) (w := b) (by simp [hb]) (by have := hw b hb; omega)
  have ht' := top_lives (n := 1) (x := 4) one_pos (by norm_num)
  unfold T11 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T11_W : ReverseQuality T11 := by
  refine ⟨1, -4, -3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := mildFacts B hw
  have h2 := h1 hB
  have ht := top_eq_zero (X := lives 1 (-4)) (w := -4) (by simp) (by norm_num)
  have ht' := top_01 B
  unfold T11 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T11_X : Existence T11 := by
  refine ⟨lives 1 5, by intro w hw; rw [eq_of_mem_replicate hw]; norm_num, ?_⟩
  have ht := top_lives (n := 1) (x := 5) one_pos (by norm_num)
  have ht' : top 0 = 0 := by unfold top; simp [Top]
  unfold Better T11 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin

/-- Add up everyone's welfare. -/
noncomputable def T12 : Pop → Pop → Prop := lex4 (stat ftot) (fun _ => 0) (fun _ => 0) (fun _ => 0)
theorem T12_S : Separable T12 := by
  intro X Y Z; unfold T12 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T12_P : Pareto T12 := by
  intro X Y h hne
  obtain ⟨_, _, _, _, _, _, _, h8⟩ := relFacts X Y h
  have h9 := h8.resolve_left hne
  unfold Better T12 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T12_E : Equality T12 := by
  intro n x B hn h
  obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hn h
  unfold Better T12 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T12_N : Priority T12 := by
  intro z; refine ⟨4, 3, 1, le_rfl, by norm_num, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B; rw [hB] at hs
  unfold T12 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T12_M : MereAddition T12 := by
  intro X x hx
  unfold T12 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T12_B : BadAddition T12 := by
  intro X x hx
  unfold Better T12 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T12_D : NonSadism T12 := by
  intro X Y Z hY hZ hY0 hZ0
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  obtain ⟨_, _, _, _, _, _, _, _, _, h2⟩ := badFacts Z hZ
  have h3 := h1 hY0; have h4 := h2 hZ0
  unfold T12 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T12_X : Existence T12 := by
  refine ⟨lives 1 5, by intro w hw; rw [eq_of_mem_replicate hw]; norm_num, ?_⟩
  unfold Better T12 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin

/-- Fewer good lives, then terrible against excellent, then add up. -/
noncomputable def T13 : Pop → Pop → Prop := lex4 (stat fgood) (fun X => stat fexc X + stat fter X) (stat ftot) (fun _ => 0)
theorem T13_S : Separable T13 := by
  intro X Y Z; unfold T13 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T13_N : Priority T13 := by
  intro z; refine ⟨4, 3, 1, le_rfl, by norm_num, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B; rw [hB] at hs
  unfold T13 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T13_B : BadAddition T13 := by
  intro X x hx
  unfold Better T13 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T13_Q : Quality T13 := by
  refine ⟨1, 4, 3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T13 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T13_V : VeryQuality T13 := by
  refine ⟨1, 4, 3, 1, -4, le_rfl, by norm_num, one_pos, one_pos, by norm_num, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T13 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T13_U : NoGain T13 := by
  intro X x hx
  unfold T13 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T13_O : NoCompensation T13 := by
  refine ⟨-4, by norm_num, fun X Y hY => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  by_cases hY0 : Y = 0
  · subst hY0; unfold T13 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
  · have h2 := h1 hY0; unfold T13 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T13_W : ReverseQuality T13 := by
  refine ⟨1, -4, -3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := mildFacts B hw
  have h2 := h1 hB
  unfold T13 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin

/-- Avoid terrible and barely good lives, then add up. -/
noncomputable def T14 : Pop → Pop → Prop := lex4 (stat fbnd) (stat ftot) (fun _ => 0) (fun _ => 0)
theorem T14_S : Separable T14 := by
  intro X Y Z; unfold T14 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T14_N : Priority T14 := by
  intro z; refine ⟨4, 3, 1, le_rfl, by norm_num, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B; rw [hB] at hs
  unfold T14 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T14_B : BadAddition T14 := by
  intro X x hx
  unfold Better T14 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T14_Q : Quality T14 := by
  refine ⟨1, 4, 3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T14 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T14_V : VeryQuality T14 := by
  refine ⟨1, 4, 3, 1, -4, le_rfl, by norm_num, one_pos, one_pos, by norm_num, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  unfold T14 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T14_O : NoCompensation T14 := by
  refine ⟨-4, by norm_num, fun X Y hY => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  by_cases hY0 : Y = 0
  · subst hY0; unfold T14 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
  · have h2 := h1 hY0; unfold T14 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T14_W : ReverseQuality T14 := by
  refine ⟨1, -4, -3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := mildFacts B hw
  have h2 := h1 hB
  unfold T14 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T14_X : Existence T14 := by
  refine ⟨lives 1 5, by intro w hw; rw [eq_of_mem_replicate hw]; norm_num, ?_⟩
  unfold Better T14 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin

/-- A world is good only if nobody falls short. -/
noncomputable def T15 : Pop → Pop → Prop := lex4 (top) (fun _ => 0) (fun _ => 0) (fun _ => 0)
theorem T15_N : Priority T15 := by
  intro z; refine ⟨4, 3, 1, le_rfl, by norm_num, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B; rw [hB] at hs
  have hB' : B ≠ 0 := by rintro rfl; simp at hB
  obtain ⟨b, hb⟩ := exists_mem_of_ne_zero hB'
  have ht := top_eq_zero (X := B + {z + 1} + F) (w := b) (by simp [hb]) (by have := hw b hb; omega)
  have ht' := top_01 (lives 1 x + {z} + F)
  unfold T15 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T15_D : NonSadism T15 := by
  intro X Y Z hY hZ hY0 hZ0
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  obtain ⟨_, _, _, _, _, _, _, _, _, h2⟩ := badFacts Z hZ
  have h3 := h1 hY0; have h4 := h2 hZ0
  obtain ⟨b, hb⟩ := exists_mem_of_ne_zero hZ0
  have ht := top_eq_zero (X := Z + X) (w := b) (by simp [hb]) (by have := hZ b hb; omega)
  have ht' := top_01 (Y + X)
  unfold T15 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T15_Q : Quality T15 := by
  refine ⟨1, 4, 3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  obtain ⟨b, hb⟩ := exists_mem_of_ne_zero hB
  have ht := top_eq_zero hb (by have := hw b hb; omega)
  have ht' := top_lives (n := 1) (x := 4) one_pos (by norm_num)
  unfold T15 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T15_V : VeryQuality T15 := by
  refine ⟨1, 4, 3, 1, -4, le_rfl, by norm_num, one_pos, one_pos, by norm_num, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  obtain ⟨b, hb⟩ := exists_mem_of_ne_zero hB
  have ht := top_eq_zero (X := B + lives 1 (-4)) (w := b) (by simp [hb]) (by have := hw b hb; omega)
  have ht' := top_lives (n := 1) (x := 4) one_pos (by norm_num)
  unfold T15 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T15_O : NoCompensation T15 := by
  refine ⟨-4, by norm_num, fun X Y hY => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  have ht := top_eq_zero (X := {-4} + Y + X) (w := -4) (by simp) (by norm_num)
  have ht' := top_01 X
  by_cases hY0 : Y = 0
  · subst hY0; unfold T15 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
  · have h2 := h1 hY0; unfold T15 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T15_W : ReverseQuality T15 := by
  refine ⟨1, -4, -3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := mildFacts B hw
  have h2 := h1 hB
  have ht := top_eq_zero (X := lives 1 (-4)) (w := -4) (by simp) (by norm_num)
  have ht' := top_01 B
  unfold T15 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T15_X : Existence T15 := by
  refine ⟨lives 1 5, by intro w hw; rw [eq_of_mem_replicate hw]; norm_num, ?_⟩
  have ht := top_lives (n := 1) (x := 5) one_pos (by norm_num)
  have ht' : top 0 = 0 := by unfold top; simp [Top]
  unfold Better T15 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega

/-- Every life above -4 adds value. -/
noncomputable def T16 : Pop → Pop → Prop := lex4 (fun X => stat ftot X + 4 * stat fsize X) (fun _ => 0) (fun _ => 0) (fun _ => 0)
theorem T16_S : Separable T16 := by
  intro X Y Z; unfold T16 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); (try simp only [stat_add]); (try omega)
theorem T16_P : Pareto T16 := by
  intro X Y h hne
  obtain ⟨_, _, _, _, _, _, _, h8⟩ := relFacts X Y h
  have h9 := h8.resolve_left hne
  unfold Better T16 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T16_E : Equality T16 := by
  intro n x B hn h
  obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hn h
  unfold Better T16 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); omega
theorem T16_N : Priority T16 := by
  intro z; refine ⟨4, 3, 1, le_rfl, by norm_num, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B; rw [hB] at hs
  unfold T16 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T16_M : MereAddition T16 := by
  intro X x hx
  unfold T16 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T16_W : ReverseQuality T16 := by
  refine ⟨1, -4, -3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := mildFacts B hw
  have h2 := h1 hB
  unfold T16 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin
theorem T16_X : Existence T16 := by
  refine ⟨lives 1 5, by intro w hw; rw [eq_of_mem_replicate hw]; norm_num, ?_⟩
  unfold Better T16 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_cons, stat_zero, Nat.cast_one, one_mul]; unf; fin

end MoralMap
