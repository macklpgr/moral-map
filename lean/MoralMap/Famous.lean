import MoralMap.Map

/-! # Where well-known views sit

A view is beaten when one of the sixteen theories keeps everything it keeps, and more. It is enough to show that
the view breaks everything the theory breaks, and one thing the theory keeps. -/

namespace MoralMap
open Multiset

/-- Any comparison that goes by average welfare whenever both worlds have people in them. -/
def ByAverage (R : Pop → Pop → Prop) : Prop :=
  ∀ X Y : Pop, X ≠ 0 → Y ≠ 0 → (R X Y ↔ Y.sum * card X ≤ X.sum * card Y)

/-- Averaging breaks everything that theory T11 breaks (S, M, U, O), and also Non-Sadism, which T11 keeps. -/
theorem average_beaten {R} (h : ByAverage R) :
    ¬ Separable R ∧ ¬ MereAddition R ∧ ¬ NoGain R ∧ ¬ NoCompensation R ∧ ¬ NonSadism R := by
  refine ⟨fun hS => ?_, fun hM => ?_, fun hU => ?_, ?_, fun hD => ?_⟩
  · have h1 := (h (lives 1 4) (lives 3 3) (by simp) (by simp)).2 (by simp)
    have h2 := (h _ _ (by simp) (by simp)).1 ((hS _ _ (lives 1 (-10))).2 h1)
    simp at h2
  · have := (h _ _ (by simp) (by simp)).1 (hM (lives 1 4) 1 one_pos); simp at this
  · have := (h _ _ (by simp) (by simp)).1 (hU (lives 1 1) 3 (by norm_num)); simp at this
  · rintro ⟨x, hx, hO⟩
    have := (h _ _ (by simp) (by simp)).1 (hO (lives 1 x) (lives 1 1) (by intro w hw; rw [eq_of_mem_replicate hw]; norm_num))
    simp at this; omega
  · have := (h _ _ (by simp) (by simp)).1 (hD (lives 10 10) (lives 100 1) (lives 1 (-1))
      (by intro w hw; rw [eq_of_mem_replicate hw]; norm_num) (by intro w hw; rw [eq_of_mem_replicate hw]; norm_num) (by simp) (by simp))
    norm_num at this

/-- Critical-level utilitarianism: add up welfare minus `c` for each person. -/
def critical (c : ℤ) (X Y : Pop) : Prop := Y.sum - c * card Y ≤ X.sum - c * card X

/-- For any critical level of 2 or more, it breaks everything that theory T10 breaks (M, D, U, W), and also O, which T10 keeps. -/
theorem critical_beaten (c : ℤ) (hc : 2 ≤ c) :
    ¬ MereAddition (critical c) ∧ ¬ NonSadism (critical c) ∧ ¬ NoGain (critical c) ∧
    ¬ ReverseQuality (critical c) ∧ ¬ NoCompensation (critical c) := by
  refine ⟨fun hM => ?_, fun hD => ?_, fun hU => ?_, ?_, ?_⟩
  · have := hM 0 1 one_pos; simp [critical] at this; omega
  · have := hD 0 (lives (2 * c.toNat) 1) (lives 1 (-1)) (by intro w hw; rw [eq_of_mem_replicate hw]; norm_num)
      (by intro w hw; rw [eq_of_mem_replicate hw]; norm_num) (by intro h0; have := congrArg card h0; simp at this; omega) (by simp)
    simp [critical] at this
    have e : max c 0 = c := max_eq_left (by omega)
    rw [e] at this; nlinarith
  · have := hU 0 (c + 1) (by omega); simp [critical] at this
  · rintro ⟨n, u, y, hy, huy, hn, h⟩
    have h1 := h (lives (n * (c - u).toNat + 1) (-1)) (by intro h0; have := congrArg card h0; simp at this) (by
      intro w hw; rw [eq_of_mem_replicate hw]; omega)
    simp only [critical, sum_replicate, card_replicate, nsmul_eq_mul] at h1; push_cast at h1
    have e : (((c - u).toNat : ℕ) : ℤ) = c - u := by omega
    rw [e] at h1
    have : (0 : ℤ) < n := by exact_mod_cast hn
    have : (0 : ℤ) ≤ n * (c - u) := by apply mul_nonneg <;> omega
    nlinarith
  · rintro ⟨x, hx, h⟩
    have := h 0 (lives 1 (2 * c - x + 1)) (by intro w hw; rw [eq_of_mem_replicate hw]; omega)
    simp [critical] at this; omega

/-- Counting only suffering (classical negative utilitarianism). -/
def onlySuffering (X Y : Pop) : Prop := stat fsuf Y ≤ stat fsuf X

/-- It breaks everything that theory T8 breaks (P, E, N, X), and also W, which T8 keeps. -/
theorem negative_beaten : ¬ Pareto onlySuffering ∧ ¬ Equality onlySuffering ∧ ¬ Priority onlySuffering ∧
    ¬ Existence onlySuffering ∧ ¬ ReverseQuality onlySuffering := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_, ?_⟩
  · have := (h {2} {1} (Rel.cons (by norm_num) Rel.zero) (by simp)).2
    apply this; simp [onlySuffering, fsuf]
  · have := (h 1 2 {1} (by simp) (by simp)).2
    apply this; simp [onlySuffering, fsuf]
  · obtain ⟨u, y, n, hy, hyu, hn, h⟩ := h (-1)
    have := h u le_rfl (lives n 1) (by simp) (by intro w hw; rw [eq_of_mem_replicate hw]; omega) 0
    have e1 : fsuf u = 0 := by simp only [fsuf]; split <;> omega
    simp [onlySuffering, e1] at this; simp [fsuf] at this
  · rintro ⟨Y, hY, h⟩
    apply h.2; simp only [onlySuffering, stat_zero]
    rw [(goodFacts Y hY).2.1]
  · rintro ⟨n, u, y, hy, huy, hn, h⟩
    have h1 := h (lives (n * (-u).toNat + 1) (-1)) (by intro h0; have := congrArg card h0; simp at this) (by
      intro w hw; rw [eq_of_mem_replicate hw]; omega)
    have e1 : fsuf u = u := by simp only [fsuf]; split <;> omega
    have e2 : fsuf (-1) = -1 := by simp [fsuf]
    simp only [onlySuffering, stat_lives, e1, e2] at h1; push_cast at h1
    have e : (((-u).toNat : ℕ) : ℤ) = -u := by omega
    rw [e] at h1; nlinarith

/-- Relieve suffering first, then add up. It breaks everything that T1 breaks (N, Q, U), and also W, which T1 keeps. -/
def sufferingFirst : Pop → Pop → Prop := lex4 (stat fsuf) (stat ftot) (stat ftot) (stat ftot)

theorem sufferingFirst_beaten : ¬ Priority sufferingFirst ∧ ¬ Quality sufferingFirst ∧ ¬ NoGain sufferingFirst ∧
    ¬ ReverseQuality sufferingFirst := by
  refine ⟨fun h => ?_, ?_, fun h => ?_, ?_⟩
  · obtain ⟨u, y, n, hy, hyu, hn, h⟩ := h (-1)
    have := h u le_rfl (lives n 1) (by simp) (by intro w hw; rw [eq_of_mem_replicate hw]; omega) 0
    have e1 : fsuf u = 0 := by simp only [fsuf]; split <;> omega
    have e2 : fsuf (-1) = -1 := by simp [fsuf]
    have e3 : fsuf 1 = 0 := by simp [fsuf]
    have e4 : fsuf 0 = 0 := by simp [fsuf]
    simp [sufferingFirst, lex4, e1, e2, e3, e4] at this
  · rintro ⟨n, u, y, hy, hyu, hn, h⟩
    have h1 := h (lives (n * u.toNat + 1) 1) (by intro h0; have := congrArg card h0; simp at this) (by
      intro w hw; rw [eq_of_mem_replicate hw]; omega)
    have e1 : fsuf u = 0 := by simp only [fsuf]; split <;> omega
    have e3 : fsuf 1 = 0 := by simp [fsuf]
    have e : ((u.toNat : ℕ) : ℤ) = u := by omega
    simp only [sufferingFirst, lex4, stat_lives, e1, e3, ftot] at h1; push_cast at h1; rw [e] at h1; omega
  · have := h 0 1 one_pos; simp [sufferingFirst, lex4, fsuf, ftot] at this
  · rintro ⟨n, u, y, hy, huy, hn, h⟩
    have h1 := h (lives (n * (-u).toNat + 1) (-1)) (by intro h0; have := congrArg card h0; simp at this) (by
      intro w hw; rw [eq_of_mem_replicate hw]; omega)
    have e1 : fsuf u = u := by simp only [fsuf]; split <;> omega
    have e2 : fsuf (-1) = -1 := by simp [fsuf]
    have e : (((-u).toNat : ℕ) : ℤ) = -u := by omega
    simp only [sufferingFirst, lex4, stat_lives, e1, e2, ftot] at h1; push_cast at h1; rw [e] at h1
    have e5 : (n : ℤ) * -u = -(n * u) := by ring
    rw [e5] at h1; omega

/-- What the four theories used above break. -/
theorem broken_by :
    (∀ p, p ∉ [Principle.S, .M, .U, .O] → Holds p T11) ∧ (∀ p, p ∉ [Principle.M, .D, .U, .W] → Holds p T10) ∧
    (∀ p, p ∉ [Principle.P, .E, .N, .X] → Holds p T8) ∧ (∀ p, p ∉ [Principle.N, .Q, .U] → Holds p T1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro p hp <;> cases p <;> first | exact absurd (by decide) hp | skip
  exacts [T11_P, T11_E, T11_N, T11_B, T11_D, T11_Q, T11_V, T11_W, T11_X,
    T10_S, T10_P, T10_E, T10_N, T10_B, T10_Q, T10_V, T10_O, T10_X,
    T8_S, T8_M, T8_B, T8_D, T8_Q, T8_V, T8_U, T8_O, T8_W,
    T1_S, T1_P, T1_E, T1_M, T1_B, T1_D, T1_V, T1_O, T1_W, T1_X]

end MoralMap
