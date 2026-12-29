import MoralMap.Robust
import MoralMap.Sixth

/-! # The strict map, and what no reading can change

Five principles contain a "there is". The strict readings ask for more: a loss from any ceiling (N), every
population size (Q, V, W), and arbitrarily large good worlds (X). -/

namespace MoralMap
open Multiset Principle

/-- N, strict: however high the ceiling `y`, a fall to `y` or below by enough well-off people outweighs one step for one person. -/
def PriorityAll (R : Pop → Pop → Prop) : Prop := ∀ z y : ℤ, 3 ≤ y → ∃ (u : ℤ) (n : ℕ), y < u ∧ 0 < n ∧
  ∀ x, u ≤ x → ∀ B : Pop, card B = n → Within 1 y B → ∀ F : Pop, R (lives n x + {z} + F) (B + {z + 1} + F)

/-- X, strict: at some level, arbitrarily large good worlds are better than an empty one. -/
def ExistenceAll (R : Pop → Pop → Prop) : Prop := ∃ y : ℤ, 0 < y ∧ ∀ r0 : ℕ, ∃ r, r0 ≤ r ∧ Better R (lives r y) 0

theorem PriorityAll.one {R} (h : PriorityAll R) : Priority R := by
  intro z; obtain ⟨u, n, h1, h2, h3⟩ := h z 3 le_rfl; exact ⟨u, 3, n, le_rfl, h1, h2, h3⟩
theorem ExistenceAll.one {R} (h : ExistenceAll R) : Existence R := by
  obtain ⟨y, hy, h⟩ := h; obtain ⟨r, _, h⟩ := h 0; exact ⟨_, good_lives hy, h⟩

def Strict : Principle → (Pop → Pop → Prop) → Prop
  | N => PriorityAll | X => ExistenceAll | p => HoldsAll p

theorem Strict.holds {R} {p : Principle} (h : Strict p R) : Holds p R := by
  cases p
  case N => exact PriorityAll.one h
  case X => exact ExistenceAll.one h
  all_goals exact HoldsAll.holds h

/-! ## The two clashes the strict readings add -/

/-- Lifting with a ceiling: `m` people rise from `z` to `t` while others fall from `x` to `y`. -/
theorem lift_to {R} (hr : Reflexive' R) (ht : Transitive' R) (hN : PriorityAll R) (y : ℤ) (hy : 3 ≤ y) (z : ℤ) (d : ℕ) :
    ∃ (u : ℤ) (k : ℕ), y < u ∧ ∀ x, u ≤ x → ∀ F : Pop, R (lives k x + {z} + F) (lives k y + {z + d} + F) := by
  induction d with
  | zero => exact ⟨y + 1, 0, by omega, fun x _ F => by simpa using hr _⟩
  | succ d ih =>
    obtain ⟨u, k, hu, h⟩ := ih
    obtain ⟨u', n, hyu, hn, h'⟩ := hN (z + d) y hy
    refine ⟨max u u', k + n, lt_of_lt_of_le hu (le_max_left _ _), fun x hx F => ?_⟩
    have h1 := h x (le_trans (le_max_left _ _) hx) (lives n x + F)
    have h2 := h' x (le_trans (le_max_right _ _) hx) (lives n y) (by simp) (within_lives (by omega) le_rfl) (lives k y + F)
    have e1 : lives (k + n) x + {z} + F = lives k x + {z} + (lives n x + F) := by simp only [lives, replicate_add]; abel
    have e2 : lives k y + {z + (d : ℤ)} + (lives n x + F) = lives n x + {z + (d : ℤ)} + (lives k y + F) := by abel
    have e3 : lives n y + {z + (d : ℤ) + 1} + (lives k y + F) = lives (k + n) y + {z + ((d + 1 : ℕ) : ℤ)} + F := by
      simp only [lives, replicate_add]; push_cast; rw [← add_assoc z]; abel
    rw [e1]; rw [e2] at h1; rw [e3] at h2; exact ht _ _ _ h1 h2

/-- E, N, D and Q clash, with no appeal to separability. -/
theorem clash_ENDQ {R} (hr : Reflexive' R) (ht : Transitive' R) (hE : Equality R) (hN : PriorityAll R) (hD : NonSadism R)
    (hQ : QualityAll R) : False := by
  obtain ⟨v, y, hy, hyv, hq⟩ := hQ
  obtain ⟨u, k, hu, h⟩ := lift_to hr ht hN v (by omega) (-1) (v + 1).toNat
  have hd : (-1 : ℤ) + (((v + 1).toNat : ℕ) : ℤ) = v := by omega
  rw [hd] at h
  obtain ⟨N0, hL⟩ := level hE (lives k u) 1 2 (by norm_num)
  have a := hL (N0 + 1) (by omega)
  have b := hD (lives k u) (lives (N0 + 1) 1) (lives 1 (-1)) (good_lives (by norm_num)) (bad_lives (by norm_num)) (lives_ne (by omega)) (lives_ne one_pos)
  have c := h u le_rfl 0
  have d := hq (k + 1) (by omega) (lives (k + (N0 + 1)) 2) (by simp only [lives, card_replicate]; omega) (within_lives (by norm_num) (by omega))
  have e1 : lives (N0 + 1) 1 + lives k u = lives k u + lives (N0 + 1) 1 := by abel
  have e2 : lives 1 (-1) + lives k u = lives k u + {-1} + 0 := by rw [single]; abel
  have e3 : lives k v + {v} + 0 = lives (k + 1) v := by simp only [lives, replicate_add, replicate_one, add_zero]
  rw [e1, e2] at b; rw [e3] at c; rw [card_replicate] at a
  exact a.2 (ht _ _ _ b (ht _ _ _ c d))

/-- N, O and X clash on their own. -/
theorem clash_NOX {R} (hr : Reflexive' R) (ht : Transitive' R) (hN : PriorityAll R) (hO : NoCompensation R) (hX : ExistenceAll R) : False := by
  obtain ⟨y, hy, hX⟩ := hX
  obtain ⟨x, hx, hO⟩ := hO
  obtain ⟨y', h3, hyy, hB⟩ : ∃ y' : ℤ, 3 ≤ y' ∧ y ≤ y' ∧ True := ⟨max 3 y, le_max_left _ _, le_max_right _ _, trivial⟩
  -- raise the terrible life to `y`, letting others fall to exactly `y`
  have key : ∀ d : ℕ, ∃ (u : ℤ) (k : ℕ), 0 < u ∧ ∀ F : Pop, R (lives k u + {x} + F) (lives k y + {x + d} + F) := by
    intro d
    have main : ∃ (u : ℤ) (k : ℕ), 0 < u ∧ ∀ w, u ≤ w → ∀ F : Pop, R (lives k w + {x} + F) (lives k y + {x + d} + F) := by
      induction d with
      | zero => exact ⟨1, 0, one_pos, fun w _ F => by simpa using hr _⟩
      | succ d ih =>
        obtain ⟨u, k, hu, h⟩ := ih
        obtain ⟨u', n, hyu, hn, h'⟩ := hN (x + d) y' h3
        refine ⟨max u u', k + n, lt_of_lt_of_le hu (le_max_left _ _), fun w hw F => ?_⟩
        have h1 := h w (le_trans (le_max_left _ _) hw) (lives n w + F)
        have h2 := h' w (le_trans (le_max_right _ _) hw) (lives n y) (by simp) (within_lives (by omega) hyy) (lives k y + F)
        have e1 : lives (k + n) w + {x} + F = lives k w + {x} + (lives n w + F) := by simp only [lives, replicate_add]; abel
        have e2 : lives k y + {x + (d : ℤ)} + (lives n w + F) = lives n w + {x + (d : ℤ)} + (lives k y + F) := by abel
        have e3 : lives n y + {x + (d : ℤ) + 1} + (lives k y + F) = lives (k + n) y + {x + ((d + 1 : ℕ) : ℤ)} + F := by
          simp only [lives, replicate_add]; push_cast; rw [← add_assoc x]; abel
        rw [e1]; rw [e2] at h1; rw [e3] at h2; exact ht _ _ _ h1 h2
    obtain ⟨u, k, hu, h⟩ := main; exact ⟨u, k, hu, h u le_rfl⟩
  obtain ⟨u, k, hu, h⟩ := key (y - x).toNat
  have hd : x + (((y - x).toNat : ℕ) : ℤ) = y := by omega
  rw [hd] at h
  obtain ⟨r, hr', hb⟩ := hX (k + 1)
  have a := hO 0 (lives k u + lives (r - (k + 1)) y) (by
    intro w hw; rcases mem_add.1 hw with hw | hw
    · exact good_lives hu w hw
    · exact good_lives hy w hw)
  have b := h (lives (r - (k + 1)) y)
  have e1 : ({x} : Pop) + (lives k u + lives (r - (k + 1)) y) + 0 = lives k u + {x} + lives (r - (k + 1)) y := by abel
  have e2 : lives k y + {y} + lives (r - (k + 1)) y = lives r y := by
    have : r = k + 1 + (r - (k + 1)) := by omega
    conv_rhs => rw [this]
    simp only [lives, replicate_add, replicate_one]
  rw [e1] at a; rw [e2] at b
  exact hb.2 (ht _ _ _ a b)

/-! ## Three more theories -/

/-- terrible lives count against, excellent lives pay them off step for step -/
def fowe : ℤ → ℤ := fun w => if w ≤ -3 then -w - 3 else if 3 ≤ w then 3 - w else 0

theorem oweGood (Y : Pop) (h : Good Y) : stat fowe Y ≤ 0 := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons a Y ih =>
    have h1 := ih (fun w hw => h w (mem_cons_of_mem hw)); have h2 := h a (mem_cons_self a Y)
    simp only [stat_cons]; simp only [fowe] at *; fin
theorem oweBad (Y : Pop) (h : Bad Y) : 0 ≤ stat fowe Y := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons a Y ih =>
    have h1 := ih (fun w hw => h w (mem_cons_of_mem hw)); have h2 := h a (mem_cons_self a Y)
    simp only [stat_cons]; simp only [fowe] at *; fin
theorem oweLow (Y : Pop) (h : Within (-3) 3 Y) : stat fowe Y = 0 := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons a Y ih =>
    have h1 := ih (fun w hw => h w (mem_cons_of_mem hw)); have h2 := h a (mem_cons_self a Y)
    simp only [stat_cons]; simp only [fowe] at *; fin
theorem oweRel (X Y : Pop) (h : Rel (fun a b : ℤ => b ≤ a) X Y) : stat fowe X ≤ stat fowe Y := by
  induction h with
  | zero => simp
  | @cons a b as bs hab _ ih => simp only [stat_cons]; simp only [fowe] at *; fin
theorem oweEquality (n : ℕ) (x : ℤ) (B : Pop) (hn : card B = n) (h : B.sum < n * x) :
    max 0 (stat fowe (lives n x)) ≤ max 0 (stat fowe B) := by
  have h1 : ∀ B : Pop, - B.sum - 3 * card B ≤ stat fowe B := by
    intro B
    induction B using Multiset.induction_on with
    | empty => simp
    | cons a B ih =>
      simp only [stat_cons, sum_cons, card_cons, fowe] at *
      push_cast; split <;> (try split) <;> omega
  have h2 := h1 B
  rw [stat_lives]
  by_cases hx : x ≤ -3
  · have : fowe x = -x - 3 := by simp [fowe, hx]
    rw [this]; rw [hn] at h2; exact max_le_max le_rfl (by nlinarith)
  · have : fowe x ≤ 0 := by simp only [fowe]; split <;> (try split) <;> omega
    have hn' : (0 : ℤ) ≤ n := by positivity
    have : (n : ℤ) * fowe x ≤ 0 := by nlinarith
    rw [max_eq_left this]; exact le_max_left _ _

/-- Clear any unpaid debt first, then the biggest total. -/
def T17 : Pop → Pop → Prop := lex4 (fun X => - max 0 (stat fowe X)) (stat ftot) (stat ftot) (stat ftot)
/-- Critical level 3: only lives above 3 add value. -/
def T18 : Pop → Pop → Prop := lex4 (fun X => stat ftot X - 3 * stat fsize X) (fun X => stat ftot X - 3 * stat fsize X) (fun X => stat ftot X - 3 * stat fsize X) (fun X => stat ftot X - 3 * stat fsize X)
/-- Clear any unpaid debt first, then critical level 4. -/
def T19 : Pop → Pop → Prop := lex4 (fun X => - max 0 (stat fowe X)) (fun X => stat ftot X - 4 * stat fsize X) (fun X => stat ftot X - 4 * stat fsize X) (fun X => stat ftot X - 4 * stat fsize X)

macro "owe" : tactic => `(tactic| (
  unfold lex4; beta_reduce
  (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true])
  (try simp only [stat_add, stat_single, stat_lives, stat_zero, Nat.cast_one, one_mul]); simp only [fowe, fsize, ftot] at *
  first | fin | (norm_num; fin) | (norm_num; omega)))

theorem T1_Xs : ExistenceAll T1 := by
  refine ⟨5, by norm_num, fun r0 => ⟨r0 + 1, by omega, ?_⟩⟩
  unfold Better T1 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_zero, Nat.cast_one, one_mul]; simp only [fowe, fsize, ftot, fter, fsuf, fgap, fexc, fgood, fbnd, fdebt]; (try norm_num); (try push_cast); (try (constructor <;> intros <;> omega)); (try omega)

theorem T2_Ns : PriorityAll T2 := by
  intro z y hy; refine ⟨y + 1, 1, by omega, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨b, rfl⟩ := card_eq_one.1 hB
  have hb := hw b (mem_singleton_self b)
  unfold T2 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_zero, Nat.cast_one, one_mul]; simp only [fowe, fsize, ftot, fter, fsuf, fgap, fexc, fgood, fbnd, fdebt]; fin

theorem T2_Xs : ExistenceAll T2 := by
  refine ⟨5, by norm_num, fun r0 => ⟨r0 + 1, by omega, ?_⟩⟩
  unfold Better T2 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_zero, Nat.cast_one, one_mul]; simp only [fowe, fsize, ftot, fter, fsuf, fgap, fexc, fgood, fbnd, fdebt]; (try norm_num); (try push_cast); (try (constructor <;> intros <;> omega)); (try omega)

theorem T4_Xs : ExistenceAll T4 := by
  refine ⟨5, by norm_num, fun r0 => ⟨r0 + 1, by omega, ?_⟩⟩
  unfold Better T4 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_zero, Nat.cast_one, one_mul]; simp only [fowe, fsize, ftot, fter, fsuf, fgap, fexc, fgood, fbnd, fdebt]; (try norm_num); (try push_cast); (try (constructor <;> intros <;> omega)); (try omega)

theorem T5_Xs : ExistenceAll T5 := by
  refine ⟨5, by norm_num, fun r0 => ⟨r0 + 1, by omega, ?_⟩⟩
  unfold Better T5 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_zero, Nat.cast_one, one_mul]; simp only [fowe, fsize, ftot, fter, fsuf, fgap, fexc, fgood, fbnd, fdebt]; (try norm_num); (try push_cast); (try (constructor <;> intros <;> omega)); (try omega)

theorem T6_Ns : PriorityAll T6 := by
  intro z y hy; refine ⟨y + 1, 1, by omega, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨b, rfl⟩ := card_eq_one.1 hB
  have hb := hw b (mem_singleton_self b)
  unfold T6 lex4; beta_reduce; simp only [stat_add, stat_single, stat_lives, Nat.cast_one, one_mul]
  refine Or.inr ⟨by simp [fsize], ?_⟩
  simp only [ftot, lt_irrefl, true_and, false_or, le_refl, and_true]; omega

theorem T17_Ps : Pareto T17 := by
  intro X Y h hne
  obtain ⟨_, _, _, _, _, _, _, h8⟩ := relFacts X Y h
  have h9 := h8.resolve_left hne
  have hd := oweRel X Y h
  unfold Better T17 lex4; beta_reduce; omega

theorem T17_Es : Equality T17 := by
  intro n x B hn h
  obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hn h
  have hd := oweEquality n x B hn h
  unfold Better T17 lex4; beta_reduce; omega

theorem T17_Ns : PriorityAll T17 := by
  intro z y hy; refine ⟨y + 1, 1, by omega, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨b, rfl⟩ := card_eq_one.1 hB
  have hb := hw b (mem_singleton_self b)
  unfold T17 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_zero, Nat.cast_one, one_mul]; simp only [fowe, fsize, ftot, fter, fsuf, fgap, fexc, fgood, fbnd, fdebt]; fin

theorem T17_Ms : MereAddition T17 := by
  intro X x hx; unfold T17; owe

theorem T17_Bs : BadAddition T17 := by
  intro X x hx; unfold Better T17; owe

theorem T17_Ds : NonSadism T17 := by
  intro X Y Z hY hZ hY0 hZ0
  obtain ⟨_, _, _, _, _, _, _, _, _, h1⟩ := goodFacts Y hY
  obtain ⟨_, _, _, _, _, _, _, _, _, h2⟩ := badFacts Z hZ
  have h3 := h1 hY0; have h4 := h2 hZ0
  have := oweGood Y hY; have := oweBad Z hZ
  unfold T17 lex4; simp only [stat_add]; omega

theorem T17_Vs : VeryQualityAll T17 := by
  refine ⟨4, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  have := oweLow B (fun w hw' => by have := hw w hw'; constructor <;> omega)
  unfold T17; owe

theorem T17_Ws : ReverseQualityAll T17 := by
  refine ⟨-4, -3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := mildFacts B hw
  have hs := stat_size B
  have := oweLow B (fun w hw' => by have := hw w hw'; constructor <;> omega)
  unfold T17; owe

theorem T17_Xs : ExistenceAll T17 := by
  refine ⟨5, by norm_num, fun r0 => ⟨r0 + 1, by omega, ?_⟩⟩
  unfold Better T17 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_zero, Nat.cast_one, one_mul]; simp only [fowe, fsize, ftot, fter, fsuf, fgap, fexc, fgood, fbnd, fdebt]; (try norm_num); (try push_cast); (try (constructor <;> intros <;> omega)); (try omega)

theorem T9_Ns : PriorityAll T9 := by
  exact fun z y _ => ⟨y + 1, 1, by omega, one_pos, fun x _ B _ _ F => by simp [T9, lex4]⟩

theorem T18_Ss : Separable T18 := by
  intro X Y Z; unfold T18 lex4; simp only [stat_add]; constructor <;> intro h <;> omega

theorem T18_Ps : Pareto T18 := by
  intro X Y h hne
  obtain ⟨_, _, _, _, _, _, _, h8⟩ := relFacts X Y h
  have h9 := h8.resolve_left hne
  have hd := oweRel X Y h
  unfold Better T18 lex4; beta_reduce; omega

theorem T18_Es : Equality T18 := by
  intro n x B hn h
  obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hn h
  have hd := oweEquality n x B hn h
  unfold Better T18 lex4; beta_reduce; omega

theorem T18_Ns : PriorityAll T18 := by
  intro z y hy; refine ⟨y + 1, 1, by omega, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨b, rfl⟩ := card_eq_one.1 hB
  have hb := hw b (mem_singleton_self b)
  unfold T18 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_zero, Nat.cast_one, one_mul]; simp only [fowe, fsize, ftot, fter, fsuf, fgap, fexc, fgood, fbnd, fdebt]; fin

theorem T18_Bs : BadAddition T18 := by
  intro X x hx; unfold Better T18; owe

theorem T18_Qs : QualityAll T18 := by
  refine ⟨4, 3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  have := oweLow B (fun w hw' => by have := hw w hw'; constructor <;> omega)
  unfold T18; owe

theorem T18_Vs : VeryQualityAll T18 := by
  refine ⟨4, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  have := oweLow B (fun w hw' => by have := hw w hw'; constructor <;> omega)
  unfold T18; owe

theorem T18_Xs : ExistenceAll T18 := by
  refine ⟨5, by norm_num, fun r0 => ⟨r0 + 1, by omega, ?_⟩⟩
  unfold Better T18 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_zero, Nat.cast_one, one_mul]; simp only [fowe, fsize, ftot, fter, fsuf, fgap, fexc, fgood, fbnd, fdebt]; (try norm_num); (try push_cast); (try (constructor <;> intros <;> omega)); (try omega)

theorem T19_Ps : Pareto T19 := by
  intro X Y h hne
  obtain ⟨_, _, _, _, _, _, _, h8⟩ := relFacts X Y h
  have h9 := h8.resolve_left hne
  have hd := oweRel X Y h
  unfold Better T19 lex4; beta_reduce; omega

theorem T19_Es : Equality T19 := by
  intro n x B hn h
  obtain ⟨_, _, _, _, _⟩ := equalityFacts n x B hn h
  have hd := oweEquality n x B hn h
  unfold Better T19 lex4; beta_reduce; omega

theorem T19_Ns : PriorityAll T19 := by
  intro z y hy; refine ⟨y + 1, 1, by omega, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨b, rfl⟩ := card_eq_one.1 hB
  have hb := hw b (mem_singleton_self b)
  unfold T19 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_zero, Nat.cast_one, one_mul]; simp only [fowe, fsize, ftot, fter, fsuf, fgap, fexc, fgood, fbnd, fdebt]; fin

theorem T19_Bs : BadAddition T19 := by
  intro X x hx; unfold Better T19; owe

theorem T19_Qs : QualityAll T19 := by
  refine ⟨5, 3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  have := oweLow B (fun w hw' => by have := hw w hw'; constructor <;> omega)
  unfold T19; owe

theorem T19_Vs : VeryQualityAll T19 := by
  refine ⟨5, 3, 1, -4, le_rfl, by norm_num, one_pos, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := lowFacts B hw
  have hs := stat_size B
  have := oweLow B (fun w hw' => by have := hw w hw'; constructor <;> omega)
  unfold T19; owe

theorem T19_Ws : ReverseQualityAll T19 := by
  refine ⟨-4, -3, le_rfl, by norm_num, fun n hn B hc hw => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := mildFacts B hw
  have hs := stat_size B
  have := oweLow B (fun w hw' => by have := hw w hw'; constructor <;> omega)
  unfold T19; owe

theorem T19_Xs : ExistenceAll T19 := by
  refine ⟨5, by norm_num, fun r0 => ⟨r0 + 1, by omega, ?_⟩⟩
  unfold Better T19 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_zero, Nat.cast_one, one_mul]; simp only [fowe, fsize, ftot, fter, fsuf, fgap, fexc, fgood, fbnd, fdebt]; (try norm_num); (try push_cast); (try (constructor <;> intros <;> omega)); (try omega)

theorem T12_Ns : PriorityAll T12 := by
  intro z y hy; refine ⟨y + 1, 1, by omega, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨b, rfl⟩ := card_eq_one.1 hB
  have hb := hw b (mem_singleton_self b)
  unfold T12 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_zero, Nat.cast_one, one_mul]; simp only [fowe, fsize, ftot, fter, fsuf, fgap, fexc, fgood, fbnd, fdebt]; fin

theorem T12_Xs : ExistenceAll T12 := by
  refine ⟨5, by norm_num, fun r0 => ⟨r0 + 1, by omega, ?_⟩⟩
  unfold Better T12 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_zero, Nat.cast_one, one_mul]; simp only [fowe, fsize, ftot, fter, fsuf, fgap, fexc, fgood, fbnd, fdebt]; (try norm_num); (try push_cast); (try (constructor <;> intros <;> omega)); (try omega)

theorem T13_Ns : PriorityAll T13 := by
  intro z y hy; refine ⟨y + 1, 1, by omega, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨b, rfl⟩ := card_eq_one.1 hB
  have hb := hw b (mem_singleton_self b)
  have a1 : fgood x = -1 := by simp only [fgood]; rw [if_pos (by omega)]
  have a2 : fgood b = -1 := by simp only [fgood]; rw [if_pos (by omega)]
  have a3 : fter x = 0 := by simp only [fter]; rw [if_neg (by omega)]
  have a4 : fter b = 0 := by simp only [fter]; rw [if_neg (by omega)]
  have a5 : fexc x = x - 3 := by simp only [fexc]; rw [if_pos (by omega)]
  have a6 : fexc b ≤ y - 3 := by simp only [fexc]; split <;> omega
  have a7 : fgood (z + 1) ≤ fgood z := by simp only [fgood]; split <;> split <;> omega
  have a8 : fexc (z + 1) + fter (z + 1) ≤ fexc z + fter z + 1 := by simp only [fexc, fter]; fin
  unfold T13 lex4; beta_reduce; simp only [stat_add, stat_single, stat_lives, Nat.cast_one, one_mul, a1, a2, a3, a4, a5]
  have a9 : ftot x + ftot z ≥ ftot b + ftot (z + 1) := by simp only [ftot]; omega
  omega

theorem T16_Ns : PriorityAll T16 := by
  intro z y hy; refine ⟨y + 1, 1, by omega, one_pos, fun x hx B hB hw F => ?_⟩
  obtain ⟨b, rfl⟩ := card_eq_one.1 hB
  have hb := hw b (mem_singleton_self b)
  unfold T16 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_zero, Nat.cast_one, one_mul]; simp only [fowe, fsize, ftot, fter, fsuf, fgap, fexc, fgood, fbnd, fdebt]; fin

theorem T16_Xs : ExistenceAll T16 := by
  refine ⟨5, by norm_num, fun r0 => ⟨r0 + 1, by omega, ?_⟩⟩
  unfold Better T16 lex4; beta_reduce; (try simp only [lt_irrefl, true_and, false_or, le_refl, and_true]); simp only [stat_add, stat_single, stat_lives, stat_zero, Nat.cast_one, one_mul]; simp only [fowe, fsize, ftot, fter, fsuf, fgap, fexc, fgood, fbnd, fdebt]; (try norm_num); (try push_cast); (try (constructor <;> intros <;> omega)); (try omega)

/-! ## The strict map -/

def strictClashes : List (List Principle) :=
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
   [.S, .E, .N, .M, .V],
   [.S, .E, .N, .D, .W],
   [.S, .E, .N, .Q, .W],
   [.S, .E, .N, .V, .W],
   [.E, .N, .D, .Q],
   [.N, .O, .X]]

def strictKept : List (List Principle) :=
  [[.S, .P, .E, .M, .B, .D, .V, .O, .W, .X],
   [.S, .P, .N, .M, .B, .D, .Q, .V, .W, .X],
   [.S, .P, .E, .B, .D, .Q, .V, .U, .O, .W],
   [.S, .P, .E, .B, .D, .Q, .V, .O, .W, .X],
   [.S, .P, .M, .B, .D, .Q, .V, .O, .W, .X],
   [.S, .P, .E, .N, .B, .Q, .V, .U, .O],
   [.P, .E, .N, .M, .B, .D, .V, .W, .X],
   [.S, .M, .B, .D, .Q, .V, .U, .O, .W],
   [.S, .N, .M, .D, .Q, .V, .U, .O, .W],
   [.S, .P, .E, .N, .B, .Q, .V, .X],
   [.P, .E, .N, .B, .Q, .V, .W, .X],
   [.S, .P, .E, .N, .M, .B, .D, .X],
   [.S, .N, .B, .Q, .V, .U, .O, .W],
   [.S, .P, .E, .N, .M, .W, .X]]

theorem twenty_six : strictClashes.length = 26 := rfl
theorem fourteen : strictKept.length = 14 := rfl

theorem strict_sound {R} (hr : Reflexive' R) (ht : Transitive' R) : ∀ c ∈ strictClashes, ¬ ∀ p ∈ c, Strict p R := by
  intro c hc h
  have key : ∀ c ∈ strictClashes, c ∈ clashes ∨ c = [.E, .N, .D, .Q] ∨ c = [.N, .O, .X] := by decide
  rcases key c hc with old | rfl | rfl
  · exact clash_sound hr ht c old (fun p hp => (h p hp).holds)
  · exact clash_ENDQ hr ht (h .E (by decide)) (h .N (by decide)) (h .D (by decide)) (h .Q (by decide))
  · exact clash_NOX hr ht (h .N (by decide)) (h .O (by decide)) (h .X (by decide))

theorem strict_theories : ∀ k ∈ strictKept, ∃ R, Ranking R ∧ ∀ p ∈ k, Strict p R := by
  intro k hk
  simp only [strictKept, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨T1, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T1_S, T1_P, T1_E, T1_M, T1_B, T1_D, T1_V', T1_O, T1_W', T1_Xs]
  · refine ⟨T2, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T2_S, T2_P, T2_Ns, T2_M, T2_B, T2_D, T2_Q', T2_V', T2_W', T2_Xs]
  · refine ⟨T3, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T3_S, T3_P, T3_E, T3_B, T3_D, T3_Q', T3_V', T3_U, T3_O, T3_W']
  · refine ⟨T4, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T4_S, T4_P, T4_E, T4_B, T4_D, T4_Q', T4_V', T4_O, T4_W', T4_Xs]
  · refine ⟨T5, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T5_S, T5_P, T5_M, T5_B, T5_D, T5_Q', T5_V', T5_O, T5_W', T5_Xs]
  · refine ⟨T6, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T6_S, T6_P, T6_E, T6_Ns, T6_B, T6_Q', T6_V', T6_U, T6_O]
  · refine ⟨T17, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T17_Ps, T17_Es, T17_Ns, T17_Ms, T17_Bs, T17_Ds, T17_Vs, T17_Ws, T17_Xs]
  · refine ⟨T8, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T8_S, T8_M, T8_B, T8_D, T8_Q', T8_V', T8_U, T8_O, T8_W']
  · refine ⟨T9, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T9_S, T9_Ns, T9_M, T9_D, T9_Q', T9_V', T9_U, T9_O, T9_W']
  · refine ⟨T18, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T18_Ss, T18_Ps, T18_Es, T18_Ns, T18_Bs, T18_Qs, T18_Vs, T18_Xs]
  · refine ⟨T19, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T19_Ps, T19_Es, T19_Ns, T19_Bs, T19_Qs, T19_Vs, T19_Ws, T19_Xs]
  · refine ⟨T12, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T12_S, T12_P, T12_E, T12_Ns, T12_M, T12_B, T12_D, T12_Xs]
  · refine ⟨T13, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T13_S, T13_Ns, T13_B, T13_Q', T13_V', T13_U, T13_O, T13_W']
  · refine ⟨T16, ⟨lex4_trans _ _ _ _, lex4_complete _ _ _ _⟩, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [T16_S, T16_P, T16_E, T16_Ns, T16_M, T16_W', T16_Xs]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem strict_covers : ∀ s p e n m b d q v u o w x : Bool,
    (strictClashes.any (fun c => c.all (pick s p e n m b d q v u o w x)) ||
     strictKept.any (fun k => Principle.all.all (fun a => !(pick s p e n m b d q v u o w x a) || k.contains a))) = true := by
  decide

theorem strict_settled (s : Principle → Prop) :
    (∃ c ∈ strictClashes, ∀ p ∈ c, s p) ∨ (∃ k ∈ strictKept, ∀ p, s p → p ∈ k) := by
  classical
  have h := strict_covers (decide (s S)) (decide (s P)) (decide (s E)) (decide (s N)) (decide (s M)) (decide (s B))
    (decide (s D)) (decide (s Q)) (decide (s V)) (decide (s U)) (decide (s O)) (decide (s W)) (decide (s X))
  have e : ∀ a, pick (decide (s S)) (decide (s P)) (decide (s E)) (decide (s N)) (decide (s M)) (decide (s B))
    (decide (s D)) (decide (s Q)) (decide (s V)) (decide (s U)) (decide (s O)) (decide (s W)) (decide (s X)) a = decide (s a) := by
    intro a; cases a <;> rfl
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, hc, h⟩ | ⟨k, hk, h⟩
  · left; refine ⟨c, hc, fun p hp => ?_⟩
    have := (List.all_eq_true.1 h) p hp; rw [e] at this; exact of_decide_eq_true this
  · right; refine ⟨k, hk, fun p hp => ?_⟩
    have := (List.all_eq_true.1 h) p (mem_all p)
    rw [e, decide_eq_true hp] at this; simpa using this

/-- **The strict map.** -/
theorem strict_map (s : Principle → Prop) :
    (∃ R, Ranking R ∧ ∀ p, s p → Strict p R) ↔ ∀ c ∈ strictClashes, ∃ p ∈ c, ¬ s p := by
  constructor
  · rintro ⟨R, hR, h⟩ c hc
    by_contra hcon; push_neg at hcon
    exact strict_sound hR.refl hR.trans c hc (fun p hp => h p (hcon p hp))
  · intro h
    rcases strict_settled s with ⟨c, hc, hs⟩ | ⟨k, hk, hs⟩
    · obtain ⟨p, hp, hn⟩ := h c hc; exact absurd (hs p hp) hn
    · obtain ⟨R, hR, hR'⟩ := strict_theories k hk; exact ⟨R, hR, fun p hp => hR' p (hs p hp)⟩

theorem strictClashes_minimal : ∀ c ∈ strictClashes, ∀ p ∈ c, ∃ k ∈ strictKept, ∀ a ∈ c, a ≠ p → a ∈ k := by decide
theorem strictKept_maximal : ∀ k ∈ strictKept, ∀ p ∈ Principle.all, p ∉ k → ∃ c ∈ strictClashes, ∀ a ∈ c, a ∈ k ∨ a = p := by decide

/-- **What no reading can change.** Take any wording of the thirteen that is at least as demanding as `Holds` and no
more demanding than `Strict`. Every ranking breaks at least three; a ranking that breaks only three breaks one of the
five listed sets; and each of the five is achieved. -/
theorem same_five (H : Principle → (Pop → Pop → Prop) → Prop) (h1 : ∀ p R, Strict p R → H p R) (h2 : ∀ p R, H p R → Holds p R) :
    (∀ R, Ranking R → ∀ a b, ∃ p, p ≠ a ∧ p ≠ b ∧ ¬ H p R) ∧
    (∀ R, Ranking R → ∀ a b c, (∀ p, p ≠ a → p ≠ b → p ≠ c → H p R) →
      ∃ f ∈ fiveWays, a ∈ f ∧ b ∈ f ∧ c ∈ f ∧ ∀ p ∈ f, p = a ∨ p = b ∨ p = c) ∧
    (∀ f ∈ fiveWays, ∃ R, Ranking R ∧ ∀ p, p ∉ f → H p R) := by
  refine ⟨fun R hR a b => ?_, fun R hR a b c h => ?_, fun f hf => ?_⟩
  · obtain ⟨p, ha, hb, h⟩ := at_least_three hR a b; exact ⟨p, ha, hb, fun k => h (h2 p R k)⟩
  · exact exactly_five hR a b c (fun p x y z => h2 p R (h p x y z))
  · have key : ∀ f ∈ fiveWays, ∃ k ∈ strictKept, ∀ p ∈ Principle.all, p ∉ f → p ∈ k := by decide
    obtain ⟨k, hk, h⟩ := key f hf
    obtain ⟨R, hR, h'⟩ := strict_theories k hk
    exact ⟨R, hR, fun p hp => h1 p R (h' p (h p (mem_all p) hp))⟩

end MoralMap
