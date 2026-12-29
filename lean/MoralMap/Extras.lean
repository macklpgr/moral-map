import MoralMap.Strict
import MoralMap.Permissive
import MoralMap.Famous

/-! # Four results that answer a referee -/

namespace MoralMap
open Multiset Principle

/-! ## Silence everywhere: no clash at all -/

/-- N in the permissive wording too: the small gain is never strictly better. -/
def PriorityPermits (R : Pop → Pop → Prop) : Prop := ∀ z : ℤ, ∃ (u y : ℤ) (n : ℕ), 3 ≤ y ∧ y < u ∧ 0 < n ∧
  ∀ x, u ≤ x → ∀ B : Pop, card B = n → Within 1 y B → ∀ F : Pop, ¬ Better R (B + {z + 1} + F) (lives n x + {z} + F)

/-- Say that one world is at least as good only when two very different theories, T3 and T12, agree. -/
def agree (X Y : Pop) : Prop := T3 X Y ∧ T12 X Y

/-- **With permissive wording throughout and no completeness, all thirteen hold together.** -/
theorem silence : Reflexive' agree ∧ Transitive' agree ∧ PriorityPermits agree ∧ ∀ p, p ≠ N → Permits p agree := by
  have r3 : Reflexive' T3 := lex4_refl _ _ _ _
  have r12 : Reflexive' T12 := lex4_refl _ _ _ _
  have t3 : Transitive' T3 := lex4_trans _ _ _ _
  have t12 : Transitive' T12 := lex4_trans _ _ _ _
  refine ⟨fun X => ⟨r3 X, r12 X⟩, fun X Y Z h k => ⟨t3 _ _ _ h.1 k.1, t12 _ _ _ h.2 k.2⟩, ?_, fun p hp => ?_⟩
  · intro z; refine ⟨5, 3, 1, le_rfl, by norm_num, one_pos, fun x hx B hB hw F h => ?_⟩
    obtain ⟨b, rfl⟩ := card_eq_one.1 hB
    have hb := hw b (mem_singleton_self b)
    have h1 := h.1.2
    simp only [T12, lex4, stat_add, stat_single, stat_lives, Nat.cast_one, one_mul, ftot] at h1; omega
  · cases p with
    | N => exact absurd rfl hp
    | S => intro X Y Z; exact and_congr (T3_S X Y Z) (T12_S X Y Z)
    | P => intro X Y h k; exact ⟨⟨(T3_P X Y h k).1, (T12_P X Y h k).1⟩, fun c => (T3_P X Y h k).2 c.1⟩
    | E => intro n x B h k; exact ⟨⟨(T3_E n x B h k).1, (T12_E n x B h k).1⟩, fun c => (T3_E n x B h k).2 c.1⟩
    | B => intro X x h; exact ⟨⟨(T3_B X x h).1, (T12_B X x h).1⟩, fun c => (T3_B X x h).2 c.1⟩
    | M =>
      intro X x hx h; have h1 := h.1.2
      simp only [T12, lex4, stat_add, stat_single, ftot] at h1; omega
    | D =>
      intro X Y Z hY hZ hY0 hZ0 h; have h1 := h.1.2
      obtain ⟨_, _, _, _, _, _, _, _, _, a⟩ := goodFacts Y hY
      obtain ⟨_, _, _, _, _, _, _, _, _, b⟩ := badFacts Z hZ
      have := a hY0; have := b hZ0
      simp only [T12, lex4, stat_add] at h1; omega
    | Q =>
      refine ⟨1, 4, 3, le_rfl, by norm_num, one_pos, fun B hB hw h => ?_⟩
      have h1 := h.1.1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, a⟩ := lowFacts B hw
      have := a hB
      simp only [T3, lex4, stat_lives, Nat.cast_one, one_mul] at h1; unf; fin
    | V =>
      refine ⟨1, 4, 3, 1, -4, le_rfl, by norm_num, one_pos, one_pos, by norm_num, fun B hB hw h => ?_⟩
      have h1 := h.1.1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, a⟩ := lowFacts B hw
      have := a hB
      simp only [T3, lex4, stat_add, stat_lives, Nat.cast_one, one_mul] at h1; unf; fin
    | U =>
      intro X x hx h; have h1 := h.1.1
      simp only [T3, lex4, stat_add, stat_single] at h1; unf; fin
    | O =>
      refine ⟨-4, by norm_num, fun X Y hY h => ?_⟩
      have h1 := h.1.1
      obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := goodFacts Y hY
      simp only [T3, lex4, stat_add, stat_single] at h1; unf; fin
    | W =>
      refine ⟨1, -4, -3, le_rfl, by norm_num, one_pos, fun B hB hw h => ?_⟩
      have h1 := h.1.1
      obtain ⟨_, _, _, _, _, _, _, _, a⟩ := mildFacts B hw
      have := a hB
      simp only [T3, lex4, stat_lives, Nat.cast_one, one_mul] at h1; unf; fin
    | X =>
      refine ⟨lives 1 1, by intro w hw; rw [eq_of_mem_replicate hw]; norm_num, fun h => ?_⟩
      have h1 := h.2
      simp only [T12, lex4, stat_lives, stat_zero, Nat.cast_one, one_mul, ftot] at h1; omega

/-- Dropping completeness changes nothing in the strict map either, while the principles keep their demanding wording. -/
theorem strict_incomplete_map (s : Principle → Prop) :
    (∃ R, Reflexive' R ∧ Transitive' R ∧ ∀ p, s p → Strict p R) ↔ ∀ c ∈ strictClashes, ∃ p ∈ c, ¬ s p := by
  constructor
  · rintro ⟨R, hr, ht, h⟩ c hc
    by_contra hcon; push_neg at hcon
    exact strict_sound hr ht c hc (fun p hp => h p (hcon p hp))
  · intro h; obtain ⟨R, hR, h'⟩ := (strict_map s).2 h; exact ⟨R, hR.refl, hR.trans, h'⟩

/-! ## The comparison that keeps all thirteen has no circles of "better" -/

theorem beats_total {X Y : Pop} (h : Beats X Y) : Y.sum < X.sum := by
  rcases h with ⟨_, h⟩ | ⟨Z, h1, h2, rfl⟩ | ⟨Z, h1, h2, rfl⟩
  · exact h
  · obtain ⟨_, _, _, a, _, _, _, _, _, b⟩ := badFacts Z h2
    have := b h1; rw [stat_tot] at a; simp; omega
  · have hZ : Z ≠ 0 := by rintro rfl; simp at h1
    obtain ⟨_, _, _, a, _, _, _, _, _, b⟩ := goodFacts Z h2
    have := b hZ; rw [stat_tot] at a; simp; omega

/-- Strictly better in `loose` always raises the total, so no chain of strict improvements returns to its start. -/
theorem loose_better_total {X Y : Pop} (h : Better loose X Y) : Y.sum < X.sum := by
  have : Beats X Y := by by_contra hc; exact h.2 hc
  exact beats_total this

/-! ## The two zeros hold for the strict wording as well -/

/-- The strict wording of the permissive principles. -/
def StrictPermits : Principle → (Pop → Pop → Prop) → Prop
  | N => fun R => ∀ z y : ℤ, 3 ≤ y → ∃ (u : ℤ) (n : ℕ), y < u ∧ 0 < n ∧
      ∀ x, u ≤ x → ∀ B : Pop, card B = n → Within 1 y B → ∀ F : Pop, ¬ Better R (B + {z + 1} + F) (lives n x + {z} + F)
  | Q => fun R => ∃ u y : ℤ, 3 ≤ y ∧ y < u ∧ ∀ n : ℕ, 0 < n → ∀ B : Pop, n ≤ card B → Within 1 y B → ¬ Better R B (lives n u)
  | V => fun R => ∃ (u y : ℤ) (m : ℕ) (x : ℤ), 3 ≤ y ∧ y < u ∧ 0 < m ∧ x < 0 ∧
      ∀ n : ℕ, 0 < n → ∀ B : Pop, n ≤ card B → Within 1 y B → ¬ Better R (B + lives m x) (lives n u)
  | W => fun R => ∃ u y : ℤ, y ≤ -3 ∧ u < y ∧ ∀ n : ℕ, 0 < n → ∀ B : Pop, n ≤ card B → Within y (-1) B → ¬ Better R (lives n u) B
  | X => fun R => ∃ y : ℤ, 0 < y ∧ ∀ r0 : ℕ, ∃ r, r0 ≤ r ∧ ¬ R 0 (lives r y)
  | p => Permits p

/-- What T3 allows, `agree` never reverses. -/
theorem agree_keeps {X Y : Pop} (h : T3 X Y) : ¬ Better agree Y X := by
  rintro ⟨⟨h1, h2⟩, h3⟩
  exact h3 ⟨h, by unfold T3 lex4 at h h1; unfold T12 lex4 at *; beta_reduce at *; omega⟩

theorem silence_strict : Reflexive' agree ∧ Transitive' agree ∧ ∀ p, StrictPermits p agree := by
  obtain ⟨hr, ht, _, h⟩ := silence
  refine ⟨hr, ht, fun p => ?_⟩
  cases p with
  | N =>
    intro z y hy; refine ⟨y + 2, 1, by omega, one_pos, fun x hx B hB hw F h => ?_⟩
    obtain ⟨b, rfl⟩ := card_eq_one.1 hB
    have hb := hw b (mem_singleton_self b)
    have h1 := h.1.2
    simp only [T12, lex4, stat_add, stat_single, stat_lives, Nat.cast_one, one_mul, ftot] at h1; omega
  | Q => obtain ⟨u, y, h1, h2, h3⟩ := T3_Q'; exact ⟨u, y, h1, h2, fun n hn B hB hw => agree_keeps (h3 n hn B hB hw)⟩
  | V =>
    obtain ⟨u, y, m, x, h1, h2, h3, h4, h5⟩ := T3_V'
    exact ⟨u, y, m, x, h1, h2, h3, h4, fun n hn B hB hw => agree_keeps (h5 n hn B hB hw)⟩
  | W => obtain ⟨u, y, h1, h2, h3⟩ := T3_W'; exact ⟨u, y, h1, h2, fun n hn B hB hw => agree_keeps (h3 n hn B hB hw)⟩
  | X =>
    refine ⟨1, one_pos, fun r0 => ⟨r0 + 1, by omega, fun h => ?_⟩⟩
    have h1 := h.2
    simp only [T12, lex4, stat_lives, stat_zero, ftot] at h1; push_cast at h1; omega
  | S => exact h S (by decide)
  | P => exact h P (by decide)
  | E => exact h E (by decide)
  | M => exact h M (by decide)
  | B => exact h B (by decide)
  | D => exact h D (by decide)
  | U => exact h U (by decide)
  | O => exact h O (by decide)

/-- Without transitivity all thirteen hold in the strict wording too. -/
theorem without_transitivity_strict : ∀ p, Strict p loose := by
  have h := without_transitivity.2
  intro p
  cases p with
  | N =>
    intro z y hy; refine ⟨y + 2, 1, by omega, one_pos, fun x hx B hB hw F => ?_⟩
    obtain ⟨b, rfl⟩ := card_eq_one.1 hB
    have hb := hw b (mem_singleton_self b)
    rintro (⟨h1, h2⟩ | ⟨Z, h1, h2, h3⟩ | ⟨Z, h1, h2, h3⟩)
    · simp at h2; omega
    · have h4 := congrArg card h3; have h5 := card_pos.2 h1
      simp only [lives, card_add, card_replicate, card_singleton] at h4; omega
    · have h4 := congrArg card h3
      simp only [lives, card_add, card_replicate, card_singleton] at h4; omega
  | Q =>
    refine ⟨4, 3, le_rfl, by norm_num, fun n hn B hB hw => ?_⟩
    obtain ⟨_, _, _, a4, _, _, _, _, _, _, a11⟩ := lowFacts B hw
    rw [stat_tot, stat_size] at a4
    rintro (⟨h1, h2⟩ | ⟨A, h1, h2, h3⟩ | ⟨A, h1, h2, h3⟩)
    · simp at h1 h2; rw [h1] at a4; push_cast at a4; omega
    · have := congrArg card h3; have := card_pos.2 h1; simp at *; omega
    · have := hw 4 (by rw [h3]; exact mem_add.2 (Or.inr (mem_replicate.2 ⟨by omega, rfl⟩))); omega
  | V =>
    refine ⟨4, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hB hw => ?_⟩
    rintro (⟨h1, h2⟩ | ⟨A, h1, h2, h3⟩ | ⟨A, h1, h2, h3⟩)
    · simp only [lives, card_add, card_replicate] at h1; omega
    · have := congrArg card h3; simp at this; omega
    · have h4 : (4 : ℤ) ∈ B + lives 1 (-4) := by rw [h3]; exact mem_add.2 (Or.inr (mem_replicate.2 ⟨by omega, rfl⟩))
      rcases mem_add.1 h4 with h4 | h4
      · have := hw 4 h4; omega
      · have := eq_of_mem_replicate h4; omega
  | W =>
    refine ⟨-4, -3, le_rfl, by norm_num, fun n hn B hB hw => ?_⟩
    obtain ⟨_, _, _, a4, _, _, _, _, _⟩ := mildFacts B hw
    rw [stat_tot, stat_size] at a4
    rintro (⟨h1, h2⟩ | ⟨A, h1, h2, h3⟩ | ⟨A, h1, h2, h3⟩)
    · simp at h1 h2; rw [← h1] at a4; push_cast at a4; omega
    · have := hw (-4) (by rw [h3]; exact mem_add.2 (Or.inr (mem_replicate.2 ⟨by omega, rfl⟩))); omega
    · have := congrArg card h3; have := card_pos.2 (show A ≠ 0 by rintro rfl; simp at h1); simp at *; omega
  | X =>
    refine ⟨1, one_pos, fun r0 => ⟨r0 + 2, by omega, better_loose (Or.inr (Or.inr ⟨lives (r0 + 2) 1, by simp, ?_, by simp⟩))⟩⟩
    intro w hw; rw [eq_of_mem_replicate hw]; norm_num
  | S => exact h S
  | P => exact h P
  | E => exact h E
  | M => exact h M
  | B => exact h B
  | D => exact h D
  | U => exact h U
  | O => exact h O

/-! ## The sixth theorem as published does fail -/

/-- T17 satisfies all five conditions with Weak Quality Addition as published. (Sarkisyan 2026 gave the first such example.) -/
theorem published_sixth_fails : Ranking T17 ∧ EgalitarianDominance T17 ∧ Priority T17 ∧ NonElitism T17 ∧ WeakNonSadism T17 ∧
    WeakQualityAddition T17 := by
  refine ⟨⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, ?_, PriorityAll.one T17_Ns, ?_, ?_, ?_⟩
  · intro n x B hn hB h
    exact T17_Es n x B hB (below_sum x n hn B hB h)
  · intro x y hxy; refine ⟨1, one_pos, fun D hD => ?_⟩
    have key : stat fowe (lives (1 + 1) (x - 1) + D) ≤ stat fowe ({x} + lives 1 y + D) ∨
        (stat fowe (lives (1 + 1) (x - 1) + D) ≤ 0) := by
      by_cases hy : -3 ≤ y
      · right
        have hD' : ∀ D : Pop, Within y x D → stat fowe D ≤ 0 := by
          intro D
          induction D using Multiset.induction_on with
          | empty => simp
          | cons a D ih =>
            intro h; have h1 := ih (fun w hw => h w (mem_cons_of_mem hw)); have h2 := h a (mem_cons_self a D)
            simp only [stat_cons]; simp only [fowe] at *; fin
        have := hD' D hD
        simp only [stat_add, stat_lives]; push_cast; simp only [fowe]; fin
      · left; simp only [stat_add, stat_lives, stat_single]; push_cast; simp only [fowe]; fin
    have h2 : stat ftot (lives (1 + 1) (x - 1) + D) ≥ stat ftot ({x} + lives 1 y + D) := by
      simp only [stat_add, stat_lives, stat_single, ftot]; push_cast; omega
    unfold T17 lex4; beta_reduce; omega
  · refine ⟨-1, 1, by norm_num, one_pos, fun y hy k C => ?_⟩
    have h1 := oweGood (lives k y) (good_lives hy)
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := goodFacts (lives k y) (good_lives hy)
    have h2 : stat fowe (lives 1 (-1)) = 0 := by simp [fowe]
    have h3 : stat ftot (lives 1 (-1)) = -1 := by simp [ftot]
    unfold T17 lex4; simp only [stat_add]; omega
  · intro X
    obtain ⟨k, hk, hk'⟩ : ∃ k : ℕ, stat fowe X ≤ k ∧ -(k : ℤ) ≤ stat fowe X := ⟨(stat fowe X).natAbs, by omega, by omega⟩
    refine ⟨-4, k + 1, 4, 3, k + 1, by norm_num, by omega, le_rfl, by norm_num, by omega, fun z hz B hB => ?_⟩
    have h1 := oweLow B (fun w hw => by have := hB w hw; constructor <;> omega)
    have h2 : stat fowe (lives (k + 1) (-4)) = k + 1 := by simp [fowe, add_comm]
    have h3 : stat fowe (lives (k + 1) z) ≤ -((k : ℤ) + 1) := by
      rw [stat_lives]
      have : fowe z ≤ -1 := by simp only [fowe]; fin
      have h0 : (0 : ℤ) ≤ (k : ℤ) := by positivity
      push_cast; nlinarith
    unfold T17 lex4; simp only [stat_add]; omega

/-! ## The average view is beaten under the strict readings too -/

/-- Averaging breaks S, M, D, U, O and B. T19 breaks only the first five, in the strict readings. -/
theorem average_beaten_strict : (∀ R, ByAverage R → ¬ Separable R ∧ ¬ MereAddition R ∧ ¬ NoGain R ∧ ¬ NoCompensation R ∧
    ¬ NonSadism R ∧ ¬ BadAddition R) ∧ (∀ p, p ∉ [Principle.S, .M, .D, .U, .O] → Strict p T19) := by
  refine ⟨fun R h => ?_, fun p hp => ?_⟩
  · obtain ⟨a, b, c, d, e⟩ := average_beaten h
    refine ⟨a, b, c, d, e, fun hB => ?_⟩
    have := (hB (lives 1 (-5)) (-1) (by norm_num)).2
    exact this ((h _ _ (by simp) (by simp)).2 (by simp))
  · cases p <;> first | exact absurd (by decide) hp | skip
    exacts [T19_Ps, T19_Es, T19_Ns, T19_Bs, T19_Qs, T19_Vs, T19_Ws, T19_Xs]

/-- Counting only suffering breaks P, E, N, X and W. T8 breaks only the first four, in the strict readings. -/
theorem negative_beaten_strict : ∀ p, p ∉ [Principle.P, .E, .N, .X] → Strict p T8 := by
  intro p hp
  cases p <;> first | exact absurd (by decide) hp | skip
  exacts [T8_S, T8_M, T8_B, T8_D, T8_Q', T8_V', T8_U, T8_O, T8_W']

/-- With U worded for any number of people at once, U and X contradict each other outright, transitivity or not. -/
theorem many_person_U {R} (hU : ∀ X Y : Pop, Good Y → R X (Y + X)) (hX : Existence R) : False := by
  obtain ⟨Y, hY, h⟩ := hX; exact h.2 (by simpa using hU 0 Y hY)

end MoralMap
