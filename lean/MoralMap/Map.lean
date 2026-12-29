import MoralMap.Clashes
import MoralMap.Theories

/-! # The map: every combination of the thirteen principles is settled -/

namespace MoralMap
open Multiset

/-- The thirteen principles, by letter. -/
inductive Principle | S | P | E | N | M | B | D | Q | V | U | O | W | X
  deriving DecidableEq

open Principle

def Principle.all : List Principle := [.S, .P, .E, .N, .M, .B, .D, .Q, .V, .U, .O, .W, .X]

/-- What each principle says about a comparison `R`. -/
def Holds : Principle → (Pop → Pop → Prop) → Prop
  | S => Separable | P => Pareto | E => Equality | N => Priority | M => MereAddition
  | B => BadAddition | D => NonSadism | Q => Quality | V => VeryQuality | U => NoGain
  | O => NoCompensation | W => ReverseQuality | X => Existence

/-- A ranking: any two worlds can be compared, and the comparisons are transitive. -/
structure Ranking (R : Pop → Pop → Prop) : Prop where
  trans : Transitive' R
  complete : Complete' R

theorem Ranking.refl {R} (h : Ranking R) : Reflexive' R := fun X => (h.complete X X).elim id id

def clashes : List (List Principle) :=
  [[.E, .M, .Q],
   [.P, .M, .U],
   [.E, .M, .U],
   [.U, .X],
   [.S, .E, .N, .D, .V],
   [.S, .E, .N, .B, .W],
   [.P, .N, .D, .U],
   [.E, .N, .D, .U],
   [.N, .B, .D, .U],
   [.P, .N, .D, .O],
   [.E, .N, .D, .O],
   [.N, .B, .D, .O],
   [.P, .N, .U, .W],
   [.E, .N, .U, .W],
   [.P, .N, .O, .W],
   [.E, .N, .O, .W],
   [.E, .N, .M, .O],
   [.P, .N, .M, .O],
   [.N, .M, .B, .U],
   [.N, .M, .B, .O],
   [.N, .M, .O, .X],
   [.S, .E, .N, .M, .V],
   [.S, .E, .N, .D, .W],
   [.S, .E, .N, .Q, .W],
   [.S, .E, .N, .V, .W],
   [.S, .E, .N, .D, .Q],
   [.S, .N, .D, .O, .X]]

/-- What each of the sixteen theories keeps. -/
def kept : List (List Principle) :=
  [[.S, .P, .E, .M, .B, .D, .V, .O, .W, .X],
   [.S, .P, .N, .M, .B, .D, .Q, .V, .W, .X],
   [.S, .P, .E, .B, .D, .Q, .V, .U, .O, .W],
   [.S, .P, .E, .B, .D, .Q, .V, .O, .W, .X],
   [.S, .P, .M, .B, .D, .Q, .V, .O, .W, .X],
   [.S, .P, .E, .N, .B, .Q, .V, .U, .O],
   [.P, .E, .N, .M, .B, .D, .V, .W, .X],
   [.S, .M, .B, .D, .Q, .V, .U, .O, .W],
   [.S, .N, .M, .D, .Q, .V, .U, .O, .W],
   [.S, .P, .E, .N, .B, .Q, .V, .O, .X],
   [.P, .E, .N, .B, .D, .Q, .V, .W, .X],
   [.S, .P, .E, .N, .M, .B, .D, .X],
   [.S, .N, .B, .Q, .V, .U, .O, .W],
   [.S, .N, .B, .Q, .V, .O, .W, .X],
   [.N, .D, .Q, .V, .O, .W, .X],
   [.S, .P, .E, .N, .M, .W, .X]]

theorem twenty_seven : clashes.length = 27 := rfl
theorem sixteen : kept.length = 16 := rfl

theorem nocomp_all {R} (hr : Reflexive' R) (ht : Transitive' R) (hN : Priority R) (hO : NoCompensation R) :
    ∀ z : ℤ, z < 0 → Escape R z := by
  obtain ⟨_, _, _, h⟩ := escape_of_nocomp hr ht hN hO; exact h

/-- **Every clash is real**, for any reflexive and transitive comparison, complete or not. -/
theorem clash_sound {R} (hr : Reflexive' R) (ht : Transitive' R) : ∀ c ∈ clashes, ¬ ∀ p ∈ c, Holds p R := by
  intro c hc h
  simp only [clashes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · replace h : ∀ p : Principle, p ∈ ([.E, .M, .Q] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.E, .M, .Q] : List Principle)) → Holds p R := h
    exact clash_M_E_Q hr ht (h .M (by decide)) (h .E (by decide)) (h .Q (by decide))
  · replace h : ∀ p : Principle, p ∈ ([.P, .M, .U] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.P, .M, .U] : List Principle)) → Holds p R := h
    exact clash_M_U_raise ht (h .M (by decide)) (h .U (by decide)) (raise_of_pareto (h .P (by decide)))
  · replace h : ∀ p : Principle, p ∈ ([.E, .M, .U] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.E, .M, .U] : List Principle)) → Holds p R := h
    exact clash_M_U_raise ht (h .M (by decide)) (h .U (by decide)) (raise_of_equality (h .E (by decide)))
  · replace h : ∀ p : Principle, p ∈ ([.U, .X] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.U, .X] : List Principle)) → Holds p R := h
    exact clash_U_X hr ht (h .U (by decide)) (h .X (by decide))
  · replace h : ∀ p : Principle, p ∈ ([.S, .E, .N, .D, .V] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.S, .E, .N, .D, .V] : List Principle)) → Holds p R := h
    exact clash_dom_D hr ht (h .E (by decide)) (h .N (by decide)) (dominates_of_V hr ht (h .S (by decide)) (raise_of_equality (h .E (by decide))) (h .N (by decide)) (h .V (by decide))) (h .D (by decide))
  · replace h : ∀ p : Principle, p ∈ ([.S, .E, .N, .B, .W] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.S, .E, .N, .B, .W] : List Principle)) → Holds p R := h
    exact clash_SENW_B hr ht (h .S (by decide)) (h .E (by decide)) (h .N (by decide)) (h .W (by decide)) (h .B (by decide))
  · replace h : ∀ p : Principle, p ∈ ([.P, .N, .D, .U] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.P, .N, .D, .U] : List Principle)) → Holds p R := h
    exact clash_escape_D_raise ht (escape_of_neutral hr ht (h .N (by decide)) (h .U (by decide)) (-1) (by norm_num)) (h .D (by decide)) (raise_of_pareto (h .P (by decide)))
  · replace h : ∀ p : Principle, p ∈ ([.E, .N, .D, .U] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.E, .N, .D, .U] : List Principle)) → Holds p R := h
    exact clash_escape_D_raise ht (escape_of_neutral hr ht (h .N (by decide)) (h .U (by decide)) (-1) (by norm_num)) (h .D (by decide)) (raise_of_equality (h .E (by decide)))
  · replace h : ∀ p : Principle, p ∈ ([.N, .B, .D, .U] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.N, .B, .D, .U] : List Principle)) → Holds p R := h
    exact clash_escape_D_B ht (escape_of_neutral hr ht (h .N (by decide)) (h .U (by decide)) (-1) (by norm_num)) (h .D (by decide)) (h .B (by decide))
  · replace h : ∀ p : Principle, p ∈ ([.P, .N, .D, .O] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.P, .N, .D, .O] : List Principle)) → Holds p R := h
    exact clash_escape_D_raise ht ((nocomp_all hr ht (h .N (by decide)) (h .O (by decide))) (-1) (by norm_num)) (h .D (by decide)) (raise_of_pareto (h .P (by decide)))
  · replace h : ∀ p : Principle, p ∈ ([.E, .N, .D, .O] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.E, .N, .D, .O] : List Principle)) → Holds p R := h
    exact clash_escape_D_raise ht ((nocomp_all hr ht (h .N (by decide)) (h .O (by decide))) (-1) (by norm_num)) (h .D (by decide)) (raise_of_equality (h .E (by decide)))
  · replace h : ∀ p : Principle, p ∈ ([.N, .B, .D, .O] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.N, .B, .D, .O] : List Principle)) → Holds p R := h
    exact clash_escape_D_B ht ((nocomp_all hr ht (h .N (by decide)) (h .O (by decide))) (-1) (by norm_num)) (h .D (by decide)) (h .B (by decide))
  · replace h : ∀ p : Principle, p ∈ ([.P, .N, .U, .W] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.P, .N, .U, .W] : List Principle)) → Holds p R := h
    exact clash_escape_W_raise ht (escape_of_neutral hr ht (h .N (by decide)) (h .U (by decide))) (h .W (by decide)) (raise_of_pareto (h .P (by decide)))
  · replace h : ∀ p : Principle, p ∈ ([.E, .N, .U, .W] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.E, .N, .U, .W] : List Principle)) → Holds p R := h
    exact clash_escape_W_raise ht (escape_of_neutral hr ht (h .N (by decide)) (h .U (by decide))) (h .W (by decide)) (raise_of_equality (h .E (by decide)))
  · replace h : ∀ p : Principle, p ∈ ([.P, .N, .O, .W] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.P, .N, .O, .W] : List Principle)) → Holds p R := h
    exact clash_escape_W_raise ht (nocomp_all hr ht (h .N (by decide)) (h .O (by decide))) (h .W (by decide)) (raise_of_pareto (h .P (by decide)))
  · replace h : ∀ p : Principle, p ∈ ([.E, .N, .O, .W] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.E, .N, .O, .W] : List Principle)) → Holds p R := h
    exact clash_escape_W_raise ht (nocomp_all hr ht (h .N (by decide)) (h .O (by decide))) (h .W (by decide)) (raise_of_equality (h .E (by decide)))
  · replace h : ∀ p : Principle, p ∈ ([.E, .N, .M, .O] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.E, .N, .M, .O] : List Principle)) → Holds p R := h
    exact clash_N_M_O_raise hr ht (h .N (by decide)) (h .M (by decide)) (h .O (by decide)) (raise_of_equality (h .E (by decide)))
  · replace h : ∀ p : Principle, p ∈ ([.P, .N, .M, .O] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.P, .N, .M, .O] : List Principle)) → Holds p R := h
    exact clash_N_M_O_raise hr ht (h .N (by decide)) (h .M (by decide)) (h .O (by decide)) (raise_of_pareto (h .P (by decide)))
  · replace h : ∀ p : Principle, p ∈ ([.N, .M, .B, .U] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.N, .M, .B, .U] : List Principle)) → Holds p R := h
    exact clash_escape_M_B hr ht (escape_of_neutral hr ht (h .N (by decide)) (h .U (by decide)) (-1) (by norm_num)) (h .M (by decide)) (h .B (by decide))
  · replace h : ∀ p : Principle, p ∈ ([.N, .M, .B, .O] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.N, .M, .B, .O] : List Principle)) → Holds p R := h
    exact clash_escape_M_B hr ht ((nocomp_all hr ht (h .N (by decide)) (h .O (by decide))) (-1) (by norm_num)) (h .M (by decide)) (h .B (by decide))
  · replace h : ∀ p : Principle, p ∈ ([.N, .M, .O, .X] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.N, .M, .O, .X] : List Principle)) → Holds p R := h
    exact clash_N_M_O_X hr ht (h .N (by decide)) (h .M (by decide)) (h .O (by decide)) (h .X (by decide))
  · replace h : ∀ p : Principle, p ∈ ([.S, .E, .N, .M, .V] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.S, .E, .N, .M, .V] : List Principle)) → Holds p R := h
    exact clash_dom_M hr ht (h .E (by decide)) (dominates_of_V hr ht (h .S (by decide)) (raise_of_equality (h .E (by decide))) (h .N (by decide)) (h .V (by decide))) (h .M (by decide))
  · replace h : ∀ p : Principle, p ∈ ([.S, .E, .N, .D, .W] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.S, .E, .N, .D, .W] : List Principle)) → Holds p R := h
    exact clash_SENW_D hr ht (h .S (by decide)) (h .E (by decide)) (h .N (by decide)) (h .W (by decide)) (h .D (by decide))
  · replace h : ∀ p : Principle, p ∈ ([.S, .E, .N, .Q, .W] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.S, .E, .N, .Q, .W] : List Principle)) → Holds p R := h
    exact clash_SENW_dom hr ht (h .S (by decide)) (h .E (by decide)) (h .N (by decide)) (h .W (by decide)) (dominates_of_Q hr ht (h .S (by decide)) (raise_of_equality (h .E (by decide))) (h .Q (by decide)))
  · replace h : ∀ p : Principle, p ∈ ([.S, .E, .N, .V, .W] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.S, .E, .N, .V, .W] : List Principle)) → Holds p R := h
    exact clash_SENW_dom hr ht (h .S (by decide)) (h .E (by decide)) (h .N (by decide)) (h .W (by decide)) (dominates_of_V hr ht (h .S (by decide)) (raise_of_equality (h .E (by decide))) (h .N (by decide)) (h .V (by decide)))
  · replace h : ∀ p : Principle, p ∈ ([.S, .E, .N, .D, .Q] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.S, .E, .N, .D, .Q] : List Principle)) → Holds p R := h
    exact clash_dom_D hr ht (h .E (by decide)) (h .N (by decide)) (dominates_of_Q hr ht (h .S (by decide)) (raise_of_equality (h .E (by decide))) (h .Q (by decide))) (h .D (by decide))
  · replace h : ∀ p : Principle, p ∈ ([.S, .N, .D, .O, .X] : List Principle) → Holds p R := h
    have h : ∀ p : Principle, (p ∈ ([.S, .N, .D, .O, .X] : List Principle)) → Holds p R := h
    exact clash_S_N_D_O_X hr ht (h .S (by decide)) (h .N (by decide)) (h .D (by decide)) (h .O (by decide)) (h .X (by decide))

/-- **Every theory is a ranking and keeps what it is listed as keeping.** -/
theorem theory_sound : ∀ k ∈ kept, ∃ R, Ranking R ∧ ∀ p ∈ k, Holds p R := by
  intro k hk
  simp only [kept, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨T1, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T1_S, T1_P, T1_E, T1_M, T1_B, T1_D, T1_V, T1_O, T1_W, T1_X]
  · refine ⟨T2, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T2_S, T2_P, T2_N, T2_M, T2_B, T2_D, T2_Q, T2_V, T2_W, T2_X]
  · refine ⟨T3, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T3_S, T3_P, T3_E, T3_B, T3_D, T3_Q, T3_V, T3_U, T3_O, T3_W]
  · refine ⟨T4, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T4_S, T4_P, T4_E, T4_B, T4_D, T4_Q, T4_V, T4_O, T4_W, T4_X]
  · refine ⟨T5, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T5_S, T5_P, T5_M, T5_B, T5_D, T5_Q, T5_V, T5_O, T5_W, T5_X]
  · refine ⟨T6, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T6_S, T6_P, T6_E, T6_N, T6_B, T6_Q, T6_V, T6_U, T6_O]
  · refine ⟨T7, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T7_P, T7_E, T7_N, T7_M, T7_B, T7_D, T7_V, T7_W, T7_X]
  · refine ⟨T8, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T8_S, T8_M, T8_B, T8_D, T8_Q, T8_V, T8_U, T8_O, T8_W]
  · refine ⟨T9, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T9_S, T9_N, T9_M, T9_D, T9_Q, T9_V, T9_U, T9_O, T9_W]
  · refine ⟨T10, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T10_S, T10_P, T10_E, T10_N, T10_B, T10_Q, T10_V, T10_O, T10_X]
  · refine ⟨T11, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T11_P, T11_E, T11_N, T11_B, T11_D, T11_Q, T11_V, T11_W, T11_X]
  · refine ⟨T12, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T12_S, T12_P, T12_E, T12_N, T12_M, T12_B, T12_D, T12_X]
  · refine ⟨T13, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T13_S, T13_N, T13_B, T13_Q, T13_V, T13_U, T13_O, T13_W]
  · refine ⟨T14, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T14_S, T14_N, T14_B, T14_Q, T14_V, T14_O, T14_W, T14_X]
  · refine ⟨T15, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T15_N, T15_D, T15_Q, T15_V, T15_O, T15_W, T15_X]
  · refine ⟨T16, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T16_S, T16_P, T16_E, T16_N, T16_M, T16_W, T16_X]

/-- The bookkeeping: any set of principles either contains a clash or is kept by a theory. -/
def pick (s p e n m b d q v u o w x : Bool) : Principle → Bool
  | S => s | P => p | E => e | N => n | M => m | B => b | D => d | Q => q | V => v | U => u | O => o | W => w | X => x

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem covers : ∀ s p e n m b d q v u o w x : Bool,
    (clashes.any (fun c => c.all (pick s p e n m b d q v u o w x)) ||
     kept.any (fun k => Principle.all.all (fun a => !(pick s p e n m b d q v u o w x a) || k.contains a))) = true := by
  decide

theorem settled (s : Principle → Prop) :
    (∃ c ∈ clashes, ∀ p ∈ c, s p) ∨ (∃ k ∈ kept, ∀ p, s p → p ∈ k) := by
  classical
  have h := covers (decide (s S)) (decide (s P)) (decide (s E)) (decide (s N)) (decide (s M)) (decide (s B))
    (decide (s D)) (decide (s Q)) (decide (s V)) (decide (s U)) (decide (s O)) (decide (s W)) (decide (s X))
  have e : ∀ a, pick (decide (s S)) (decide (s P)) (decide (s E)) (decide (s N)) (decide (s M)) (decide (s B))
    (decide (s D)) (decide (s Q)) (decide (s V)) (decide (s U)) (decide (s O)) (decide (s W)) (decide (s X)) a = decide (s a) := by
    intro a; cases a <;> rfl
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, hc, h⟩ | ⟨k, hk, h⟩
  · left; refine ⟨c, hc, fun p hp => ?_⟩
    have := (List.all_eq_true.1 h) p hp; rw [e] at this; exact of_decide_eq_true this
  · right; refine ⟨k, hk, fun p hp => ?_⟩
    have := (List.all_eq_true.1 h) p (by cases p <;> decide)
    rw [e, decide_eq_true hp] at this; simpa using this

/-- **The map.** Some ranking satisfies every principle in `s` exactly when `s` contains none of the 27 clashes. -/
theorem ranking_map (s : Principle → Prop) :
    (∃ R, Ranking R ∧ ∀ p, s p → Holds p R) ↔ ∀ c ∈ clashes, ∃ p ∈ c, ¬ s p := by
  constructor
  · rintro ⟨R, hR, h⟩ c hc
    by_contra hcon; push_neg at hcon
    exact clash_sound hR.refl hR.trans c hc (fun p hp => h p (hcon p hp))
  · intro h
    rcases settled s with ⟨c, hc, hs⟩ | ⟨k, hk, hs⟩
    · obtain ⟨p, hp, hn⟩ := h c hc; exact absurd (hs p hp) hn
    · obtain ⟨R, hR, hR'⟩ := theory_sound k hk; exact ⟨R, hR, fun p hp => hR' p (hs p hp)⟩

/-- Dropping completeness changes nothing while the principles keep their demanding wording. -/
theorem incomplete_map (s : Principle → Prop) :
    (∃ R, Reflexive' R ∧ Transitive' R ∧ ∀ p, s p → Holds p R) ↔ ∀ c ∈ clashes, ∃ p ∈ c, ¬ s p := by
  constructor
  · rintro ⟨R, hr, ht, h⟩ c hc
    by_contra hcon; push_neg at hcon
    exact clash_sound hr ht c hc (fun p hp => h p (hcon p hp))
  · intro h; obtain ⟨R, hR, h'⟩ := (ranking_map s).2 h; exact ⟨R, hR.refl, hR.trans, h'⟩

/-- No clash is redundant: remove any one principle from it and some theory keeps the rest. -/
theorem clashes_minimal : ∀ c ∈ clashes, ∀ p ∈ c, ∃ k ∈ kept, ∀ a ∈ c, a ≠ p → a ∈ k := by decide

/-- No theory can be improved: add any principle it lacks and a clash appears. -/
theorem theories_maximal : ∀ k ∈ kept, ∀ p ∈ Principle.all, p ∉ k → ∃ c ∈ clashes, ∀ a ∈ c, a ∈ k ∨ a = p := by decide

theorem mem_all (p : Principle) : p ∈ Principle.all := by cases p <;> decide

/-- **Every ranking breaks at least three of the thirteen.** -/
theorem at_least_three {R} (hR : Ranking R) (a b : Principle) : ∃ p, p ≠ a ∧ p ≠ b ∧ ¬ Holds p R := by
  have key : ∀ a ∈ Principle.all, ∀ b ∈ Principle.all, ∃ c ∈ clashes, a ∉ c ∧ b ∉ c := by decide
  obtain ⟨c, hc, ha, hb⟩ := key a (mem_all a) b (mem_all b)
  by_contra hcon; push_neg at hcon
  exact clash_sound hR.refl hR.trans c hc (fun p hp => hcon p (by rintro rfl; exact ha hp) (by rintro rfl; exact hb hp))

/-- The five ways to break only three. -/
def fiveWays : List (List Principle) := [[.N, .Q, .U], [.E, .U, .O], [.N, .M, .X], [.N, .M, .U], [.E, .N, .U]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem exactly_five {R} (hR : Ranking R) (a b c : Principle) (h : ∀ p, p ≠ a → p ≠ b → p ≠ c → Holds p R) :
    ∃ f ∈ fiveWays, a ∈ f ∧ b ∈ f ∧ c ∈ f ∧ ∀ p ∈ f, p = a ∨ p = b ∨ p = c := by
  have key : ∀ a ∈ Principle.all, ∀ b ∈ Principle.all, ∀ c ∈ Principle.all,
      (∃ l ∈ clashes, a ∉ l ∧ b ∉ l ∧ c ∉ l) ∨
      (∃ f ∈ fiveWays, a ∈ f ∧ b ∈ f ∧ c ∈ f ∧ ∀ p ∈ f, p = a ∨ p = b ∨ p = c) := by decide
  rcases key a (mem_all a) b (mem_all b) c (mem_all c) with ⟨l, hl, ha, hb, hc⟩ | h'
  · exact absurd (fun p hp => h p (by rintro rfl; exact ha hp) (by rintro rfl; exact hb hp) (by rintro rfl; exact hc hp))
      (clash_sound hR.refl hR.trans l hl)
  · exact h'

/-- Each of the five is achieved. -/
theorem five_achieved : ∀ f ∈ fiveWays, ∃ R, Ranking R ∧ ∀ p, p ∉ f → Holds p R := by
  intro f hf
  have key : ∀ f ∈ fiveWays, ∃ k ∈ kept, ∀ p ∈ Principle.all, p ∉ f → p ∈ k := by decide
  obtain ⟨k, hk, h⟩ := key f hf
  obtain ⟨R, hR, h'⟩ := theory_sound k hk
  exact ⟨R, hR, fun p hp => h' p (h p (mem_all p) hp)⟩

end MoralMap
