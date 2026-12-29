import MoralMap.Map

/-! # Without completeness, and without transitivity

Eight of the principles forbid or permit something, so they have a permissive wording that only
rules out the opposite verdict. In a ranking the two wordings agree. Without completeness they differ. N keeps its
demanding wording here; `MoralMap.silence` gives N the permissive wording too, and then no clash is left. -/

namespace MoralMap
open Multiset Principle

/-- The permissive wording. S, P, E, N and B keep their positive content. -/
def Permits : Principle → (Pop → Pop → Prop) → Prop
  | S => Separable | P => Pareto | E => Equality | N => Priority | B => BadAddition
  | M => fun R => ∀ (X : Pop) (x : ℤ), 0 < x → ¬ Better R X ({x} + X)
  | D => fun R => ∀ X Y Z : Pop, Good Y → Bad Z → Y ≠ 0 → Z ≠ 0 → ¬ Better R (Z + X) (Y + X)
  | Q => fun R => ∃ (n : ℕ) (u y : ℤ), 3 ≤ y ∧ y < u ∧ 0 < n ∧
      ∀ B : Pop, B ≠ 0 → Within 1 y B → ¬ Better R B (lives n u)
  | V => fun R => ∃ (n : ℕ) (u y : ℤ) (m : ℕ) (x : ℤ), 3 ≤ y ∧ y < u ∧ 0 < n ∧ 0 < m ∧ x < 0 ∧
      ∀ B : Pop, B ≠ 0 → Within 1 y B → ¬ Better R (B + lives m x) (lives n u)
  | U => fun R => ∀ (X : Pop) (x : ℤ), 0 < x → ¬ Better R ({x} + X) X
  | O => fun R => ∃ x : ℤ, x < 0 ∧ ∀ X Y : Pop, Good Y → ¬ Better R ({x} + Y + X) X
  | W => fun R => ∃ (n : ℕ) (u y : ℤ), y ≤ -3 ∧ u < y ∧ 0 < n ∧
      ∀ B : Pop, B ≠ 0 → Within y (-1) B → ¬ Better R (lives n u) B
  | X => fun R => ∃ Y : Pop, Good Y ∧ ¬ R 0 Y

/-- In a ranking the two wordings say the same thing. -/
theorem permits_iff_holds {R} (hR : Ranking R) (p : Principle) : Permits p R ↔ Holds p R := by
  have key : ∀ A B : Pop, ¬ Better R A B ↔ R B A := by
    intro A B; unfold Better
    have := hR.complete A B; tauto
  cases p <;> simp only [Permits, Holds, key, MereAddition, NonSadism, Quality, VeryQuality, NoGain,
    NoCompensation, ReverseQuality, Existence]
  constructor
  · rintro ⟨Y, hY, h⟩; exact ⟨Y, hY, (hR.complete Y 0).resolve_right h, h⟩
  · rintro ⟨Y, hY, h⟩; exact ⟨Y, hY, h.2⟩

/-- More people can only count against a world. `X` is at least as good as `Y` when `Y` is no smaller and
`X` still comes out ahead after charging `Y` one unit per extra person, by `g` first and total second. -/
def range (g : Pop → ℤ) (X Y : Pop) : Prop :=
  stat fsize X ≤ stat fsize Y ∧
    (g Y < g X ∨ (g X = g Y ∧ stat ftot Y + (stat fsize Y - stat fsize X) ≤ stat ftot X))

theorem range_refl (g) : Reflexive' (range g) := by intro X; unfold range; omega
theorem range_trans (g) : Transitive' (range g) := by intro X Y Z h1 h2; unfold range at *; omega

/-- Compare only worlds of the same size, by total. -/
def same (X Y : Pop) : Prop := stat fsize X = stat fsize Y ∧ stat ftot Y ≤ stat ftot X
theorem same_refl : Reflexive' same := by intro X; unfold same; omega
theorem same_trans : Transitive' same := by intro X Y Z h1 h2; unfold same at *; omega

def g0 : Pop → ℤ := fun _ => 0
def g1 : Pop → ℤ := fun X => stat fter X
def g2 : Pop → ℤ := fun X => stat fexc X + stat fter X
def g3 : Pop → ℤ := fun X => - max 0 (stat fdebt X)

macro "crush" : tactic => `(tactic| (
  simp only [Better, range, same, g0, g1, g2, g3, stat_add, stat_single, stat_lives, stat_zero, Nat.cast_one, one_mul] at *
  (try simp only [lt_irrefl, true_and, false_or] at *)
  unf; fin))

section
variable (g : Pop → ℤ)
theorem perm_S (h : g = g0 ∨ g = g1 ∨ g = g2) : Separable (range g) := by
  intro X Y Z; rcases h with rfl | rfl | rfl <;> simp only [range, g0, g1, g2, stat_add] <;> (try simp only [lt_irrefl, true_and, false_or] at *) <;> constructor <;> intro h <;> omega
theorem perm_P (h : g = g0 ∨ g = g1 ∨ g = g2 ∨ g = g3) : Pareto (range g) := by
  intro X Y h1 hne
  obtain ⟨_, _, _, _, _, _, _, h8⟩ := relFacts X Y h1
  have h9 := h8.resolve_left hne
  rcases h with rfl | rfl | rfl | rfl <;> simp only [Better, range, g0, g1, g2, g3] <;> (try simp only [lt_irrefl, true_and, false_or] at *) <;> omega
theorem perm_E (h : g = g0 ∨ g = g1 ∨ g = g3) : Equality (range g) := by
  intro n x B hn h1
  obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hn h1
  have hd := debtEquality n x B hn h1
  rcases h with rfl | rfl | rfl <;> simp only [Better, range, g0, g1, g3] <;> (try simp only [lt_irrefl, true_and, false_or] at *) <;> omega
theorem perm_N (h : g = g0 ∨ g = g2 ∨ g = g3) : Priority (range g) := by
  intro z; refine ⟨4, 3, 1, le_rfl, by norm_num, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B; rw [hB] at hs
  rcases h with rfl | rfl | rfl <;> crush
theorem perm_B (h : g = g0 ∨ g = g1 ∨ g = g2 ∨ g = g3) : BadAddition (range g) := by
  intro X x hx; rcases h with rfl | rfl | rfl | rfl <;> crush
theorem perm_M (h : g = g0 ∨ g = g1 ∨ g = g2 ∨ g = g3) : Permits M (range g) := by
  intro X x hx; rcases h with rfl | rfl | rfl | rfl <;> crush
theorem perm_D (h : g = g0 ∨ g = g1 ∨ g = g2 ∨ g = g3) : Permits D (range g) := by
  intro X Y Z hY hZ hY0 hZ0
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  obtain ⟨_, _, _, _, _, _, _, _, _, h2⟩ := badFacts Z hZ
  have h3 := h1 hY0; have h4 := h2 hZ0
  rcases h with rfl | rfl | rfl | rfl <;> simp only [Better, range, g0, g1, g2, g3, stat_add] <;> (try simp only [lt_irrefl, true_and, false_or] at *) <;> omega
theorem perm_Q (h : g = g0 ∨ g = g1 ∨ g = g2 ∨ g = g3) : Permits Q (range g) := by
  refine ⟨1, 4, 3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  rcases h with rfl | rfl | rfl | rfl <;> crush
theorem perm_V : Permits V (range g) := by
  refine ⟨1, 4, 3, 1, -4, le_rfl, by norm_num, one_pos, one_pos, by norm_num, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
  have h2 := h1 hB
  have : stat fsize (lives 1 4) = 1 := by simp [fsize]
  have : stat fsize (B + lives 1 (-4)) = stat fsize B + 1 := by simp [fsize]
  unfold Better range; omega
theorem perm_U : Permits U (range g) := by
  intro X x hx
  have : stat fsize ({x} + X) = 1 + stat fsize X := by simp [fsize]
  unfold Better range; omega
theorem perm_O : Permits O (range g) := by
  refine ⟨-4, by norm_num, fun X Y hY => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  have : stat fsize ({-4} + Y + X) = 1 + stat fsize Y + stat fsize X := by simp [fsize, add_assoc]
  unfold Better range; omega
theorem perm_W (h : g = g1 ∨ g = g2 ∨ g = g3) : Permits W (range g) := by
  refine ⟨1, -4, -3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := mildFacts B hw
  have h2 := h1 hB
  rcases h with rfl | rfl | rfl <;> crush
theorem perm_X (h : g = g0 ∨ g = g1 ∨ g = g2 ∨ g = g3) : Permits X (range g) := by
  refine ⟨lives 1 1, by intro w hw; rw [eq_of_mem_replicate hw]; norm_num, ?_⟩
  rcases h with rfl | rfl | rfl | rfl <;> crush
end

theorem same_keeps (p : Principle) (hp : p ≠ B) : Permits p same := by
  cases p with
  | B => exact absurd rfl hp
  | S => intro X Y Z; simp only [same, stat_add]; constructor <;> intro h <;> omega
  | P =>
    intro X Y h1 hne
    obtain ⟨_, _, _, _, _, _, _, h8⟩ := relFacts X Y h1
    have h9 := h8.resolve_left hne
    simp only [Better, same]; omega
  | E => intro n x B hn h1; obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hn h1; simp only [Better, same]; omega
  | N =>
    intro z; refine ⟨4, 3, 1, le_rfl, by norm_num, one_pos, fun x hx B hB hw F => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
    have hs := stat_size B; rw [hB] at hs; crush
  | M => intro X x hx; crush
  | D =>
    intro X Y Z hY hZ hY0 hZ0
    obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
    obtain ⟨_, _, _, _, _, _, _, _, _, h2⟩ := badFacts Z hZ
    have h3 := h1 hY0; have h4 := h2 hZ0
    simp only [Better, same, stat_add]; omega
  | Q =>
    refine ⟨1, 4, 3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
    have h2 := h1 hB; crush
  | V =>
    refine ⟨1, 4, 3, 1, -4, le_rfl, by norm_num, one_pos, one_pos, by norm_num, fun B hB hw => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h1⟩ := lowFacts B hw
    have h2 := h1 hB; crush
  | U => intro X x hx; crush
  | O =>
    refine ⟨-4, by norm_num, fun X Y hY => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY; crush
  | W =>
    refine ⟨1, -4, -3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := mildFacts B hw
    have h2 := h1 hB; crush
  | X => exact ⟨lives 1 1, by intro w hw; rw [eq_of_mem_replicate hw]; norm_num, by crush⟩

/-- The one clash that survives. It is about bad lives, and it does not need completeness. -/
theorem last_clash {R} (hr : Reflexive' R) (ht : Transitive' R) (hS : Separable R) (hE : Equality R)
    (hN : Priority R) (hB : BadAddition R) (hW : Permits W R) : False := by
  obtain ⟨n, v, y, hy, hvy, hn, hw⟩ := hW
  obtain ⟨u, k, hu, hl⟩ := lift hr ht hN n v (-1) (by omega)
  obtain ⟨K0, hL⟩ := level hE (lives k u) (-2) (-1) (by norm_num)
  have a := hL (n + K0 + 1) (by omega)
  have b := (hS _ _ (lives n (-1))).2 (raise_bg hS (raise_of_equality hE) ht hr k 3 (-1) (by norm_num) 0)
  have c := bad_many hr ht hB (K0 + 1) (-1) (by norm_num) (lives k (-1) + lives n (-1))
  have d := hl u le_rfl 0
  have e : lives (K0 + 1) (-1) + (lives k (-1) + lives n (-1)) = lives (k + (n + K0 + 1)) (-1) := by
    simp only [lives, ← replicate_add]; congr 1; omega
  rw [e] at c; rw [card_replicate, add_comm (lives k u)] at a
  simp only [add_zero] at b d
  have f : R (lives n v + lives k u) (lives (k + (n + K0 + 1)) (-1)) := by
    rw [add_comm]; exact ht _ _ _ d (ht _ _ _ b c)
  refine hw (lives (n + K0 + 1) (-2)) (lives_ne (by omega)) (within_lives (by omega) (by norm_num)) ⟨?_, fun h => ?_⟩
  · rw [← hS _ _ (lives k u)]; exact ht _ _ _ f a.1
  · exact a.2 (ht _ _ _ ((hS _ _ (lives k u)).2 h) f)

/-- **One clash left.** With N demanding, the other eight permissive, and no completeness, a set of principles can be
held together exactly when it does not contain all of S, E, N, B and W. -/
theorem permissive_map (s : Principle → Prop) :
    (∃ R, Reflexive' R ∧ Transitive' R ∧ ∀ p, s p → Permits p R) ↔ ¬ (s S ∧ s E ∧ s N ∧ s B ∧ s W) := by
  constructor
  · rintro ⟨R, hr, ht, h⟩ ⟨hS, hE, hN, hB, hW⟩
    exact last_clash hr ht (h _ hS) (h _ hE) (h _ hN) (h _ hB) (h _ hW)
  · intro h
    by_cases hW : s W
    swap
    · refine ⟨range g0, range_refl _, range_trans _, fun p hp => ?_⟩
      cases p
      exacts [perm_S _ (by tauto), perm_P _ (by tauto), perm_E _ (by tauto), perm_N _ (by tauto), perm_M _ (by tauto),
        perm_B _ (by tauto), perm_D _ (by tauto), perm_Q _ (by tauto), perm_V _, perm_U _, perm_O _, absurd hp hW, perm_X _ (by tauto)]
    by_cases hN : s N
    swap
    · refine ⟨range g1, range_refl _, range_trans _, fun p hp => ?_⟩
      cases p
      exacts [perm_S _ (by tauto), perm_P _ (by tauto), perm_E _ (by tauto), absurd hp hN, perm_M _ (by tauto),
        perm_B _ (by tauto), perm_D _ (by tauto), perm_Q _ (by tauto), perm_V _, perm_U _, perm_O _, perm_W _ (by tauto), perm_X _ (by tauto)]
    by_cases hE : s E
    swap
    · refine ⟨range g2, range_refl _, range_trans _, fun p hp => ?_⟩
      cases p
      exacts [perm_S _ (by tauto), perm_P _ (by tauto), absurd hp hE, perm_N _ (by tauto), perm_M _ (by tauto),
        perm_B _ (by tauto), perm_D _ (by tauto), perm_Q _ (by tauto), perm_V _, perm_U _, perm_O _, perm_W _ (by tauto), perm_X _ (by tauto)]
    by_cases hS : s S
    swap
    · refine ⟨range g3, range_refl _, range_trans _, fun p hp => ?_⟩
      cases p
      exacts [absurd hp hS, perm_P _ (by tauto), perm_E _ (by tauto), perm_N _ (by tauto), perm_M _ (by tauto),
        perm_B _ (by tauto), perm_D _ (by tauto), perm_Q _ (by tauto), perm_V _, perm_U _, perm_O _, perm_W _ (by tauto), perm_X _ (by tauto)]
    refine ⟨same, same_refl, same_trans, fun p hp => same_keeps p ?_⟩
    rintro rfl; exact h ⟨hS, hE, hN, hp, hW⟩

/-! ## Without transitivity -/

/-- `X` beats `Y` if it has the same size and a greater total, or `Y` is `X` with bad lives added, or `X` is
`Y` with two or more good lives added. -/
def Beats (X Y : Pop) : Prop :=
  (card X = card Y ∧ Y.sum < X.sum) ∨ (∃ Z, Z ≠ 0 ∧ Bad Z ∧ Y = Z + X) ∨ (∃ Z, 2 ≤ card Z ∧ Good Z ∧ X = Z + Y)

def loose (X Y : Pop) : Prop := ¬ Beats Y X

theorem beats_asymm {X Y : Pop} (h : Beats X Y) : ¬ Beats Y X := by
  have pos : ∀ Z : Pop, Z ≠ 0 → 0 < card Z := fun Z h => card_pos.2 h
  rintro h'
  rcases h with ⟨h1, h2⟩ | ⟨Z, h1, h2, h3⟩ | ⟨Z, h1, h2, h3⟩ <;>
  rcases h' with ⟨k1, k2⟩ | ⟨Z', k1, k2, k3⟩ | ⟨Z', k1, k2, k3⟩
  · omega
  · have := congrArg card k3; simp at this; have := pos _ k1; omega
  · have := congrArg card k3; simp at this; omega
  · have := congrArg card h3; simp at this; have := pos _ h1; omega
  · have := congrArg card h3; have := congrArg card k3; simp at *; have := pos _ h1; omega
  · rw [h3] at k3
    have e : Z = Z' := add_right_cancel k3
    subst e
    obtain ⟨w, hw⟩ := exists_mem_of_ne_zero h1
    have := h2 w hw; have := k2 w hw; omega
  · have := congrArg card h3; simp at this; omega
  · rw [h3] at k3
    have e : Z = Z' := add_right_cancel k3
    subst e
    obtain ⟨w, hw⟩ := exists_mem_of_ne_zero k1
    have := h2 w hw; have := k2 w hw; omega
  · have := congrArg card h3; have := congrArg card k3; simp at *; omega

theorem loose_complete : Complete' loose := by
  intro X Y; unfold loose; by_cases h : Beats Y X
  · right; exact beats_asymm h
  · left; exact h

theorem better_loose {X Y : Pop} (h : Beats X Y) : Better loose X Y := ⟨beats_asymm h, fun k => k h⟩

theorem not_bad_nil {Z : Pop} {X Y : Pop} (h : X = Z + Y) (hc : card X < card Y) : False := by
  have := congrArg card h; simp at this; omega

/-- **None left.** Without transitivity of `R` all thirteen hold together, in the demanding wording,
and every two worlds can still be compared. -/
theorem without_transitivity : Complete' loose ∧ ∀ p, Holds p loose := by
  refine ⟨loose_complete, fun p => ?_⟩
  cases p with
  | S =>
    intro X Y Z
    have key : Beats (Y + Z) (X + Z) ↔ Beats Y X := by
      unfold Beats
      simp only [card_add, sum_add, ← add_assoc, add_left_inj, add_lt_add_iff_right]
    unfold loose; rw [key]
  | P =>
    intro X Y h hne
    obtain ⟨_, _, _, _, h5, _, _, h8⟩ := relFacts X Y h
    have h9 := h8.resolve_left hne
    rw [stat_size, stat_size] at h5; rw [stat_tot, stat_tot] at h9
    exact better_loose (Or.inl ⟨by exact_mod_cast h5, h9⟩)
  | E => intro n x B hn h; exact better_loose (Or.inl ⟨by simp [hn], by simpa using h⟩)
  | N =>
    intro z; refine ⟨4, 3, 1, le_rfl, by norm_num, one_pos, fun x hx B hB hw F => ?_⟩
    obtain ⟨b, rfl⟩ := card_eq_one.1 hB
    have hb := hw b (mem_singleton_self b)
    rintro (⟨h1, h2⟩ | ⟨Z, h1, h2, h3⟩ | ⟨Z, h1, h2, h3⟩)
    · simp at h2; omega
    · have h4 := congrArg card h3; have h5 := card_pos.2 h1
      simp only [lives, card_add, card_replicate, card_singleton] at h4; omega
    · have h4 := congrArg card h3
      simp only [lives, card_add, card_replicate, card_singleton] at h4; omega
  | M =>
    intro X x hx
    rintro (⟨h1, h2⟩ | ⟨Z, h1, h2, h3⟩ | ⟨Z, h1, h2, h3⟩)
    · simp at h1
    · have e : {x} = Z := add_right_cancel h3
      have := h2 x (by rw [← e]; simp); omega
    · have := congrArg card h3; simp at this; omega
  | B =>
    intro X x hx
    exact better_loose (Or.inr (Or.inl ⟨{x}, by simp, by intro w hw; rw [mem_singleton.1 hw]; exact hx, rfl⟩))
  | D =>
    intro X Y Z hY hZ hY0 hZ0
    obtain ⟨y, hy⟩ := exists_mem_of_ne_zero hY0
    obtain ⟨z, hz⟩ := exists_mem_of_ne_zero hZ0
    rintro (⟨h1, h2⟩ | ⟨A, h1, h2, h3⟩ | ⟨A, h1, h2, h3⟩)
    · obtain ⟨_, _, _, a4, _, _, a7, _, _, a10⟩ := goodFacts Y hY
      obtain ⟨_, _, _, b4, _, _, b7, _, _, b10⟩ := badFacts Z hZ
      have := a10 hY0; have := b10 hZ0
      rw [stat_tot] at a4 b4; simp at h2; omega
    · rw [← add_assoc] at h3
      have e : Y = A + Z := add_right_cancel h3
      have := hY z (by rw [e]; simp [hz]); have := hZ z hz; omega
    · rw [← add_assoc] at h3
      have e : Z = A + Y := add_right_cancel h3
      have := hZ y (by rw [e]; simp [hy]); have := hY y hy; omega
  | Q =>
    refine ⟨1, 4, 3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
    obtain ⟨_, _, _, a4, _, _, _, _, _, _, a11⟩ := lowFacts B hw
    rw [stat_tot, stat_size] at a4
    have hc := card_pos.2 hB
    rintro (⟨h1, h2⟩ | ⟨A, h1, h2, h3⟩ | ⟨A, h1, h2, h3⟩)
    · simp at h1 h2; rw [h1] at a4; push_cast at a4; omega
    · have := congrArg card h3; have := card_pos.2 h1; simp at *; omega
    · have := hw 4 (by rw [h3]; simp); omega
  | V =>
    refine ⟨1, 4, 3, 1, -4, le_rfl, by norm_num, one_pos, one_pos, by norm_num, fun B hB hw => ?_⟩
    have hc := card_pos.2 hB
    rintro (⟨h1, h2⟩ | ⟨A, h1, h2, h3⟩ | ⟨A, h1, h2, h3⟩)
    · simp only [lives, card_add, card_replicate] at h1; omega
    · have := congrArg card h3; simp at this; omega
    · have h4 : (4 : ℤ) ∈ B + lives 1 (-4) := by rw [h3]; simp
      rcases mem_add.1 h4 with h4 | h4
      · have := hw 4 h4; omega
      · have := eq_of_mem_replicate h4; omega
  | U =>
    intro X x hx
    rintro (⟨h1, h2⟩ | ⟨Z, h1, h2, h3⟩ | ⟨Z, h1, h2, h3⟩)
    · simp at h1
    · have := congrArg card h3; simp at this; omega
    · have e : {x} = Z := add_right_cancel h3
      rw [← e] at h1; simp at h1
  | O =>
    refine ⟨-4, by norm_num, fun X Y hY => ?_⟩
    rintro (⟨h1, h2⟩ | ⟨Z, h1, h2, h3⟩ | ⟨Z, h1, h2, h3⟩)
    · simp at h1; omega
    · have := congrArg card h3; simp at this; omega
    · have e : {-4} + Y = Z := add_right_cancel h3
      have := h2 (-4) (by rw [← e]; simp); omega
  | W =>
    refine ⟨1, -4, -3, le_rfl, by norm_num, one_pos, fun B hB hw => ?_⟩
    obtain ⟨_, _, _, a4, _, _, _, _, _⟩ := mildFacts B hw
    rw [stat_tot, stat_size] at a4
    have hc := card_pos.2 hB
    rintro (⟨h1, h2⟩ | ⟨A, h1, h2, h3⟩ | ⟨A, h1, h2, h3⟩)
    · simp at h1 h2; rw [← h1] at a4; push_cast at a4; omega
    · have := hw (-4) (by rw [h3]; simp); omega
    · have := congrArg card h3; simp at this; omega
  | X =>
    refine ⟨lives 2 1, by intro w hw; rw [eq_of_mem_replicate hw]; norm_num, better_loose (Or.inr (Or.inr ⟨lives 2 1, by simp, ?_, by simp⟩))⟩
    intro w hw; rw [eq_of_mem_replicate hw]; norm_num

end MoralMap
