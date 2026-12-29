import Mathlib.Data.Finset.Max
import MoralMap.Extras
import MoralMap.Scale

/-! # The statements the paper quotes that follow from the maps

The one surviving clash in the strict wording, theories nothing improves on, no cycles without transitivity,
and the clash of U with X on a scale with infinitely better lives. -/

namespace MoralMap
open Multiset Principle

/-! ## One clash left, in the strict wording -/

/-- Strict and permissive, except that N keeps its demanding wording. -/
def StrictOne : Principle → (Pop → Pop → Prop) → Prop
  | N => PriorityAll | p => StrictPermits p

def g4 : Pop → ℤ := fun X => - max 0 (stat fowe X)

theorem strict_range_N (g : Pop → ℤ) (h : g = g0 ∨ g = g2 ∨ g = g4) : PriorityAll (range g) := by
  intro z y hy; refine ⟨y + 2, 1, by omega, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨b, rfl⟩ := card_eq_one.1 hB
  have hb := hw b (mem_singleton_self b)
  rcases h with rfl | rfl | rfl <;>
    simp only [range, g0, g2, g4, stat_add, stat_single, stat_lives, Nat.cast_one, one_mul] <;>
    (try simp only [lt_irrefl, true_and, false_or]) <;>
    simp only [fsize, ftot, fexc, fter, fowe] <;> fin

theorem strict_range_Q (g : Pop → ℤ) (h : g = g0 ∨ g = g2 ∨ g = g4) : StrictPermits Q (range g) := by
  refine ⟨4, 3, le_rfl, by norm_num, fun n hn B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have ho := oweLow B (fun w hw' => ⟨by have := (hw w hw').1; omega, (hw w hw').2⟩)
  have hs := stat_size B
  have e1 : stat fsize (lives n 4) = n := by simp [fsize]
  have e2 : stat ftot (lives n 4) = n * 4 := by simp [ftot]
  have e3 : stat fexc (lives n 4) = n := by simp [fexc]
  have e4 : stat fter (lives n 4) = 0 := by simp [fter]
  have e5 : stat fowe (lives n 4) = -n := by simp [fowe]
  rcases h with rfl | rfl | rfl <;> simp only [Better, range, g0, g2, g4] <;> omega

theorem strict_range_V (g : Pop → ℤ) : StrictPermits V (range g) := by
  refine ⟨4, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hB hw => ?_⟩
  have hs := stat_size B
  have e1 : stat fsize (lives n 4) = n := by simp [fsize]
  have e2 : stat fsize (B + lives 1 (-4)) = stat fsize B + 1 := by simp [fsize]
  unfold Better range; omega

theorem strict_range_W (g : Pop → ℤ) (h : g = g2 ∨ g = g4) : StrictPermits W (range g) := by
  refine ⟨-4, -3, le_rfl, by norm_num, fun n hn B hB hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := mildFacts B hw
  have ho := oweLow B (fun w hw' => ⟨(hw w hw').1, by have := (hw w hw').2; omega⟩)
  have e3 : stat fexc (lives n (-4)) = 0 := by simp [fexc]
  have e4 : stat fter (lives n (-4)) = -n := by simp [fter]
  have e5 : stat fowe (lives n (-4)) = n := by simp [fowe]
  rcases h with rfl | rfl <;> simp only [Better, range, g2, g4] <;> omega

theorem strict_range_X (g : Pop → ℤ) (h : g = g0 ∨ g = g2 ∨ g = g4) : StrictPermits X (range g) := by
  refine ⟨1, one_pos, fun r0 => ⟨r0 + 1, by omega, ?_⟩⟩
  have e1 : stat fsize (lives (r0 + 1) 1) = r0 + 1 := by simp [fsize, add_comm]
  have e2 : stat ftot (lives (r0 + 1) 1) = r0 + 1 := by simp [ftot, add_comm]
  have e3 : stat fexc (lives (r0 + 1) 1) = 0 := by simp [fexc]
  have e4 : stat fter (lives (r0 + 1) 1) = 0 := by simp [fter]
  have e5 : stat fowe (lives (r0 + 1) 1) = 0 := by simp [fowe]
  rcases h with rfl | rfl | rfl <;> simp only [range, g0, g2, g4, stat_zero] <;> omega

theorem g4_P : Pareto (range g4) := by
  intro X Y h hne
  obtain ⟨_, _, _, _, _, _, _, h8⟩ := relFacts X Y h
  have h9 := h8.resolve_left hne; have h10 := oweRel X Y h
  simp only [Better, range, g4]; omega
theorem g4_E : Equality (range g4) := by
  intro n x B hn h
  obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hn h
  have hd := oweEquality n x B hn h
  simp only [Better, range, g4]; omega
theorem g4_B : BadAddition (range g4) := by
  intro X x hx
  simp only [Better, range, g4, stat_add, stat_single, fsize, ftot, fowe]; fin
theorem g4_M : Permits M (range g4) := by
  intro X x hx
  simp only [Better, range, g4, stat_add, stat_single, fsize, ftot, fowe]; fin
theorem g4_D : Permits D (range g4) := by
  intro X Y Z hY hZ hY0 hZ0
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  obtain ⟨_, _, _, _, _, _, _, _, _, h2⟩ := badFacts Z hZ
  have h3 := h1 hY0; have h4 := h2 hZ0; have h5 := oweGood Y hY; have h6 := oweBad Z hZ
  simp only [Better, range, g4, stat_add]; omega

theorem same_strict (p : Principle) (hp : p ≠ B) : StrictOne p same := by
  cases p with
  | B => exact absurd rfl hp
  | N =>
    intro z y hy; refine ⟨y + 2, 1, by omega, one_pos, fun x hx B hB hw F => ?_⟩
    obtain ⟨b, rfl⟩ := card_eq_one.1 hB
    have hb := hw b (mem_singleton_self b)
    have key : ∀ a c : ℤ, c ≤ a → same ({a} + {z} + F) ({c} + {z + 1} + F) ∨ a < c + 1 := by
      intro a c _
      by_cases hac : c + 1 ≤ a
      · left
        refine ⟨by simp [fsize], ?_⟩
        simp only [stat_tot, sum_add, sum_singleton]; omega
      · right; omega
    have h1 := (key x b (by omega)).resolve_right (by omega)
    simpa [lives] using h1
  | Q =>
    refine ⟨4, 3, le_rfl, by norm_num, fun n hn B hB hw => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
    have hs := stat_size B
    have e1 : stat fsize (lives n 4) = n := by simp [fsize]
    have e2 : stat ftot (lives n 4) = n * 4 := by simp [ftot]
    simp only [Better, same]; omega
  | V =>
    refine ⟨4, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hB hw => ?_⟩
    have hs := stat_size B
    have e1 : stat fsize (lives n 4) = n := by simp [fsize]
    have e2 : stat fsize (B + lives 1 (-4)) = stat fsize B + 1 := by simp [fsize]
    simp only [Better, same]; omega
  | W =>
    refine ⟨-4, -3, le_rfl, by norm_num, fun n hn B hB hw => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _⟩ := mildFacts B hw
    have hs := stat_size B
    have e1 : stat fsize (lives n (-4)) = n := by simp [fsize]
    have e2 : stat ftot (lives n (-4)) = n * (-4) := by simp [ftot]
    simp only [Better, same]; omega
  | X =>
    refine ⟨1, one_pos, fun r0 => ⟨r0 + 1, by omega, ?_⟩⟩
    have e1 : stat fsize (lives (r0 + 1) 1) = r0 + 1 := by simp [fsize, add_comm]
    simp only [same, stat_zero]; omega
  | S => exact same_keeps S (by decide)
  | P => exact same_keeps P (by decide)
  | E => exact same_keeps E (by decide)
  | M => exact same_keeps M (by decide)
  | D => exact same_keeps D (by decide)
  | U => exact same_keeps U (by decide)
  | O => exact same_keeps O (by decide)

/-- **One clash left, strict wording.** With N demanding, the rest permissive, and no completeness, a set can be held
together exactly when it does not contain all of S, E, N, B and W. -/
theorem strict_permissive_map (s : Principle → Prop) :
    (∃ R, Reflexive' R ∧ Transitive' R ∧ ∀ p, s p → StrictOne p R) ↔ ¬ (s S ∧ s E ∧ s N ∧ s B ∧ s W) := by
  constructor
  · rintro ⟨R, hr, ht, h⟩ ⟨hS, hE, hN, hB, hW⟩
    refine last_clash hr ht (h S hS) (h E hE) (PriorityAll.one (h N hN)) (h B hB) ?_
    obtain ⟨u, y, h1, h2, h3⟩ := h W hW
    exact ⟨1, u, y, h1, h2, one_pos, fun B hB hw => h3 1 one_pos B (card_pos.2 hB) hw⟩
  · intro h
    by_cases hW : s W
    swap
    · refine ⟨range g0, range_refl _, range_trans _, fun p hp => ?_⟩
      cases p
      exacts [perm_S _ (by tauto), perm_P _ (by tauto), perm_E _ (by tauto), strict_range_N _ (by tauto), perm_M _ (by tauto),
        perm_B _ (by tauto), perm_D _ (by tauto), strict_range_Q _ (by tauto), strict_range_V _, perm_U _, perm_O _, absurd hp hW, strict_range_X _ (by tauto)]
    by_cases hN : s N
    swap
    · obtain ⟨hr, ht, h'⟩ := silence_strict
      refine ⟨agree, hr, ht, fun p hp => ?_⟩
      cases p
      exacts [h' S, h' P, h' E, absurd hp hN, h' M, h' B, h' D, h' Q, h' V, h' U, h' O, h' W, h' X]
    by_cases hE : s E
    swap
    · refine ⟨range g2, range_refl _, range_trans _, fun p hp => ?_⟩
      cases p
      exacts [perm_S _ (by tauto), perm_P _ (by tauto), absurd hp hE, strict_range_N _ (by tauto), perm_M _ (by tauto),
        perm_B _ (by tauto), perm_D _ (by tauto), strict_range_Q _ (by tauto), strict_range_V _, perm_U _, perm_O _, strict_range_W _ (by tauto), strict_range_X _ (by tauto)]
    by_cases hS : s S
    swap
    · refine ⟨range g4, range_refl _, range_trans _, fun p hp => ?_⟩
      cases p
      exacts [absurd hp hS, g4_P, g4_E, strict_range_N _ (by tauto), g4_M, g4_B, g4_D, strict_range_Q _ (by tauto),
        strict_range_V _, perm_U _, perm_O _, strict_range_W _ (by tauto), strict_range_X _ (by tauto)]
    refine ⟨same, same_refl, same_trans, fun p hp => same_strict p ?_⟩
    rintro rfl; exact h ⟨hS, hE, hN, hp, hW⟩

/-! ## Theories nothing improves on -/

/-- If T keeps one of the fourteen sets, no ranking keeps all that T keeps and more. -/
theorem not_improvable {T} {k} (hk : k ∈ strictKept) (hT : ∀ p ∈ k, Strict p T) {R} (hR : Ranking R)
    (h : ∀ p, Strict p T → Strict p R) : ∀ p, Strict p R → Strict p T := by
  intro p hp; by_contra hn
  obtain ⟨c, hc, h'⟩ := strictKept_maximal k hk p (mem_all p) (fun hm => hn (hT p hm))
  refine strict_sound hR.refl hR.trans c hc (fun a ha => ?_)
  rcases h' a ha with hm | rfl
  · exact h a (hT a hm)
  · exact hp

/-- The same in the loose reading. -/
theorem not_improvable_loose {T} {k} (hk : k ∈ kept) (hT : ∀ p ∈ k, Holds p T) {R} (hR : Ranking R)
    (h : ∀ p, Holds p T → Holds p R) : ∀ p, Holds p R → Holds p T := by
  intro p hp; by_contra hn
  obtain ⟨c, hc, h'⟩ := theories_maximal k hk p (mem_all p) (fun hm => hn (hT p hm))
  refine clash_sound hR.refl hR.trans c hc (fun a ha => ?_)
  rcases h' a ha with hm | rfl
  · exact h a (hT a hm)
  · exact hp

/-- Total utilitarianism cannot be improved on in either reading. -/
theorem total_not_improvable {R} (hR : Ranking R) :
    ((∀ p, Strict p T12 → Strict p R) → ∀ p, Strict p R → Strict p T12) ∧
    ((∀ p, Holds p T12 → Holds p R) → ∀ p, Holds p R → Holds p T12) := by
  refine ⟨not_improvable (k := [.S, .P, .E, .N, .M, .B, .D, .X]) (by decide) (fun p hp => ?_) hR,
    not_improvable_loose (k := [.S, .P, .E, .N, .M, .B, .D, .X]) (by decide) (fun p hp => ?_) hR⟩ <;>
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    first
    | exacts [T12_S, T12_P, T12_E, T12_Ns, T12_M, T12_B, T12_D, T12_Xs]
    | exacts [T12_S, T12_P, T12_E, T12_N, T12_M, T12_B, T12_D, T12_X]

/-- Critical level 3 cannot be improved on in the strict reading. -/
theorem critical_not_improvable {R} (hR : Ranking R) (h : ∀ p, Strict p T18 → Strict p R) :
    ∀ p, Strict p R → Strict p T18 := by
  refine not_improvable (k := [.S, .P, .E, .N, .B, .Q, .V, .X]) (by decide) (fun p hp => ?_) hR h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [T18_Ss, T18_Ps, T18_Es, T18_Ns, T18_Bs, T18_Qs, T18_Vs, T18_Xs]

/-! ## Without transitivity: no cycles, and always a best -/

theorem no_cycles (X : Pop) : ¬ Relation.TransGen (Better loose) X X := by
  have key : ∀ {X Y : Pop}, Relation.TransGen (Better loose) X Y → Y.sum < X.sum := by
    intro X Y h
    induction h with
    | single h => exact loose_better_total h
    | tail _ h ih => exact (loose_better_total h).trans ih
  exact fun h => lt_irrefl _ (key h)

theorem unbeaten (F : Finset Pop) (h : F.Nonempty) : ∃ X ∈ F, ∀ Y ∈ F, ¬ Better loose Y X := by
  obtain ⟨X, hX, hm⟩ := F.exists_max_image Multiset.sum h
  exact ⟨X, hX, fun Y hY hb => absurd (loose_better_total hb) (not_lt.2 (hm Y hY))⟩

/-! ## U against X on the scale with infinitely better lives, in the loose reading too -/

theorem Scale.still_one_loose {R : Scale.World → Scale.World → Prop} (hR : Scale.Ranking R) (hU : Scale.U R) :
    ¬ ∃ Y, Scale.Good Y ∧ Scale.Better R Y 0 := by
  rintro ⟨Y, hY, h⟩
  have key : ∀ Y : Scale.World, Scale.Good Y → R 0 Y := by
    intro Y
    induction Y using Multiset.induction_on with
    | empty => intro _; exact (hR.complete 0 0).elim id id
    | cons a Y ih =>
      intro hg
      have h1 := hU Y a (hg a (mem_cons_self a Y))
      rw [singleton_add] at h1
      exact hR.trans _ _ _ (ih fun w hw => hg w (mem_cons_of_mem hw)) h1
  exact h.2 (key Y hY)

end MoralMap
