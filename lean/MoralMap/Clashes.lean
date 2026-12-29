import MoralMap.Basic

/-! # Every clash, from transitivity alone (completeness is never used) -/

namespace MoralMap
open Multiset

variable {R : Pop → Pop → Prop}

theorem Better.trans_left (ht : Transitive' R) {X Y Z : Pop} (h : R X Y) (h' : Better R Y Z) :
    Better R X Z := ⟨ht _ _ _ h h'.1, fun k => h'.2 (ht _ _ _ k h)⟩

/-- A loop with one strict step is impossible. -/
theorem loop (ht : Transitive' R) {X Y : Pop} (h : Better R X Y) (k : R Y X) : False := h.2 k

theorem good_lives {n : ℕ} {x : ℤ} (hx : 0 < x) : Good (lives n x) := by
  intro w hw; rw [eq_of_mem_replicate hw]; exact hx
theorem bad_lives {n : ℕ} {x : ℤ} (hx : x < 0) : Bad (lives n x) := by
  intro w hw; rw [eq_of_mem_replicate hw]; exact hx
theorem within_lives {n : ℕ} {a b x : ℤ} (h : a ≤ x) (h' : x ≤ b) : Within a b (lives n x) := by
  intro w hw; rw [eq_of_mem_replicate hw]; exact ⟨h, h'⟩
theorem lives_ne {n : ℕ} {x : ℤ} (hn : 0 < n) : lives n x ≠ 0 := by
  intro h; have := congrArg card h; simp at this; omega
theorem single (x : ℤ) : ({x} : Pop) = lives 1 x := (replicate_one x).symm

/-- One person can be raised any number of steps, paid for by very well-off people. -/
theorem lift_one (hr : Reflexive' R) (ht : Transitive' R) (hN : Priority R) (z : ℤ) (d : ℕ) :
    ∃ (u : ℤ) (k : ℕ), 4 ≤ u ∧ ∀ x, u ≤ x → ∀ F : Pop,
      R (lives k x + {z} + F) (lives k 3 + {z + d} + F) := by
  induction d with
  | zero => exact ⟨4, 0, le_refl _, fun x _ F => by simpa using hr _⟩
  | succ d ih =>
    obtain ⟨u, k, hu, h⟩ := ih
    obtain ⟨u', y, n, hy, hyu, hn, h'⟩ := hN (z + d)
    refine ⟨max u u', k + n, le_trans hu (le_max_left _ _), fun x hx F => ?_⟩
    have h1 := h x (le_trans (le_max_left _ _) hx) (lives n x + F)
    have h2 := h' x (le_trans (le_max_right _ _) hx) (lives n 3) (by simp)
      (within_lives (by norm_num) hy) (lives k 3 + F)
    have e1 : lives (k + n) x + {z} + F = lives k x + {z} + (lives n x + F) := by
      rw [lives, replicate_add]; abel
    have e2 : lives k 3 + {z + (d : ℤ)} + (lives n x + F) = lives n x + {z + (d : ℤ)} + (lives k 3 + F) := by abel
    have e3 : lives n 3 + {z + (d : ℤ) + 1} + (lives k 3 + F)
        = lives (k + n) 3 + {z + ((d + 1 : ℕ) : ℤ)} + F := by
      rw [lives, lives, lives, replicate_add]; push_cast; rw [← add_assoc z]; abel
    rw [e1]; rw [e2] at h1; rw [e3] at h2; exact ht _ _ _ h1 h2

/-- `m` people can be raised from `z` to `t`, paid for by very well-off people (Condition δ). -/
theorem lift (hr : Reflexive' R) (ht : Transitive' R) (hN : Priority R) (m : ℕ) (z t : ℤ)
    (hzt : z ≤ t) : ∃ (u : ℤ) (k : ℕ), 4 ≤ u ∧ ∀ x, u ≤ x → ∀ F : Pop,
      R (lives k x + lives m z + F) (lives k 3 + lives m t + F) := by
  induction m with
  | zero => exact ⟨4, 0, le_refl _, fun x _ F => by simpa using hr _⟩
  | succ m ih =>
    obtain ⟨u, k, hu, h⟩ := ih
    obtain ⟨u', k', hu', h'⟩ := lift_one hr ht hN z (t - z).toNat
    have hd : z + (((t - z).toNat : ℕ) : ℤ) = t := by omega
    rw [hd] at h'
    refine ⟨max u u', k + k', le_trans hu (le_max_left _ _), fun x hx F => ?_⟩
    have h1 := h x (le_trans (le_max_left _ _) hx) (lives k' x + {z} + F)
    have h2 := h' x (le_trans (le_max_right _ _) hx) (lives k 3 + lives m t + F)
    have e1 : lives (k + k') x + lives (m + 1) z + F
        = lives k x + lives m z + (lives k' x + {z} + F) := by
      rw [lives, lives, replicate_add, replicate_add, replicate_one]; abel
    have e2 : lives k 3 + lives m t + (lives k' x + {z} + F)
        = lives k' x + {z} + (lives k 3 + lives m t + F) := by abel
    have e3 : lives k' 3 + {t} + (lives k 3 + lives m t + F)
        = lives (k + k') 3 + lives (m + 1) t + F := by
      simp only [lives, replicate_add, replicate_one]; abel
    rw [e1]; rw [e2] at h1; rw [e3] at h2; exact ht _ _ _ h1 h2

/-- Pareto or Equality: raising an equal population one or more levels is better. -/
def Raise (R : Pop → Pop → Prop) : Prop :=
  ∀ (n : ℕ) (x y : ℤ), 0 < n → y < x → Better R (lives n x) (lives n y)

theorem raise_of_equality (h : Equality R) : Raise R := by
  intro n x y hn hxy
  refine h n x _ (by simp) ?_
  simp only [sum_replicate, nsmul_eq_mul]
  have : (0 : ℤ) < n := by exact_mod_cast hn
  nlinarith

theorem raise_of_pareto (h : Pareto R) : Raise R := by
  intro n x y hn hxy
  refine h _ _ ?_ ?_
  · clear hn; induction n with
    | zero => simpa using Rel.zero
    | succ n ih => simp only [lives, replicate_succ]; exact Rel.cons hxy.le ih
  · intro e; have : x ∈ lives n y := by rw [← e]; simp [mem_replicate]; omega
    have := eq_of_mem_replicate this; omega

theorem mere_many (hr : Reflexive' R) (ht : Transitive' R) (hM : MereAddition R) (Y X : Pop) (hY : Good Y) :
    R (Y + X) X := by
  induction Y using Multiset.induction_on with
  | empty => simpa using hr X
  | cons a Y ih =>
    have h1 := ih (fun w hw => hY w (mem_cons_of_mem hw))
    have h2 := hM (Y + X) a (hY a (mem_cons_self a Y))
    have e : a ::ₘ Y + X = {a} + (Y + X) := by rw [← singleton_add]; abel
    rw [e]; exact ht _ _ _ h2 h1

theorem neutral_many (hr : Reflexive' R) (ht : Transitive' R) (hU : NoGain R) (Y X : Pop) (hY : Good Y) :
    R X (Y + X) := by
  induction Y using Multiset.induction_on with
  | empty => simpa using hr X
  | cons a Y ih =>
    have h1 := ih (fun w hw => hY w (mem_cons_of_mem hw))
    have h2 := hU (Y + X) a (hY a (mem_cons_self a Y))
    have e : a ::ₘ Y + X = {a} + (Y + X) := by rw [← singleton_add]; abel
    rw [e]; exact ht _ _ _ h1 h2

theorem bad_many (hr : Reflexive' R) (ht : Transitive' R) (hB : BadAddition R) (n : ℕ) (x : ℤ) (hx : x < 0) (X : Pop) :
    R X (lives n x + X) := by
  induction n with
  | zero => simpa using hr X
  | succ n ih =>
    have h2 := (hB (lives n x + X) x hx).1
    have e : lives (n + 1) x + X = {x} + (lives n x + X) := by
      rw [lives, replicate_succ, ← singleton_add]; abel
    rw [e]; exact ht _ _ _ ih h2

/-! ## Clashes that do not need separability -/

/-- The Mere Addition Paradox. -/
theorem clash_M_E_Q (hr : Reflexive' R) (ht : Transitive' R) (hM : MereAddition R) (hE : Equality R) (hQ : Quality R) : False := by
  obtain ⟨n, u, y, hy, hyu, hn, h⟩ := hQ
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (n : ℤ) * u ≤ N := ⟨(n * u).toNat, Int.self_le_toNat _⟩
  have h1 : Better R (lives (n + N) 2) (lives N 1 + lives n u) := by
    refine hE _ _ _ (by simp; omega) ?_
    simp only [sum_add, sum_replicate, nsmul_eq_mul]; push_cast
    have : (0 : ℤ) < n := by exact_mod_cast hn
    nlinarith
  have h2 := mere_many hr ht hM (lives N 1) (lives n u) (good_lives (by norm_num))
  have h3 := h (lives (n + N) 2) (lives_ne (by omega)) (within_lives (by norm_num) (by omega))
  exact h1.2 (ht _ _ _ h2 h3)

theorem clash_M_U_raise (ht : Transitive' R) (hM : MereAddition R) (hU : NoGain R) (hP : Raise R) : False := by
  have h1 := hM 0 1 (by norm_num); have h2 := hU 0 2 (by norm_num)
  have h3 := hP 1 2 1 (by norm_num) (by norm_num)
  simp only [add_zero, single] at h1 h2
  exact h3.2 (ht _ _ _ h1 h2)

theorem clash_U_X (hr : Reflexive' R) (ht : Transitive' R) (hU : NoGain R) (hX : Existence R) : False := by
  obtain ⟨Y, hY, h⟩ := hX
  exact h.2 (by simpa using neutral_many hr ht hU Y 0 hY)

/-- With NoGain or No Compensation, a world containing a very bad life is at least as good as
some world of lives at level 3, whatever else is in it. -/
def Escape (R : Pop → Pop → Prop) (x : ℤ) : Prop :=
  ∀ (m : ℕ) (Y F : Pop), 0 < m → Good Y → ∃ k : ℕ, 0 < k ∧ R (lives m x + F) (lives k 3 + Y + F)

theorem escape_of_neutral (hr : Reflexive' R) (ht : Transitive' R) (hN : Priority R) (hU : NoGain R) (x : ℤ) (hx : x < 0) :
    Escape R x := by
  intro m Y F hm hY
  obtain ⟨u, k, hu, h⟩ := lift hr ht hN m x 3 (by omega)
  refine ⟨k + m, by omega, ?_⟩
  have h1 := neutral_many hr ht hU (lives k u + Y) (lives m x + F) (by
    intro w hw; rcases mem_add.1 hw with hw | hw
    · rw [eq_of_mem_replicate hw]; omega
    · exact hY w hw)
  have h2 := h u le_rfl (Y + F)
  have e1 : lives k u + Y + (lives m x + F) = lives k u + lives m x + (Y + F) := by abel
  have e2 : lives k 3 + lives m 3 + (Y + F) = lives (k + m) 3 + Y + F := by
    rw [lives, lives, lives, replicate_add]; abel
  rw [e1] at h1; rw [e2] at h2; exact ht _ _ _ h1 h2

theorem escape_of_nocomp (hr : Reflexive' R) (ht : Transitive' R) (hN : Priority R) (hO : NoCompensation R) :
    ∃ x : ℤ, x < 0 ∧ Escape R x ∧ ∀ (z : ℤ), z < 0 → Escape R z := by
  obtain ⟨x, hx, h⟩ := hO
  have key : ∀ z : ℤ, z < 0 → Escape R z := by
    intro z hz m Y F hm hY
    obtain ⟨u1, k1, hu1, h1⟩ := lift hr ht hN m z 3 (by omega)
    obtain ⟨u2, k2, hu2, h2⟩ := lift hr ht hN 1 x 3 (by omega)
    refine ⟨k1 + m + k2 + 1, by omega, ?_⟩
    have a := h (lives m z + F) (lives k1 u1 + lives k2 u2 + Y) (by
      intro w hw; rcases mem_add.1 hw with hw | hw
      · rcases mem_add.1 hw with hw | hw <;> rw [eq_of_mem_replicate hw] <;> omega
      · exact hY w hw)
    have b := h1 u1 le_rfl ({x} + lives k2 u2 + Y + F)
    have c := h2 u2 le_rfl (lives k1 3 + lives m 3 + Y + F)
    have e1 : {x} + (lives k1 u1 + lives k2 u2 + Y) + (lives m z + F)
        = lives k1 u1 + lives m z + ({x} + lives k2 u2 + Y + F) := by abel
    have e2 : lives k1 3 + lives m 3 + ({x} + lives k2 u2 + Y + F)
        = lives k2 u2 + lives 1 x + (lives k1 3 + lives m 3 + Y + F) := by rw [← single]; abel
    have e3 : lives k2 3 + lives 1 3 + (lives k1 3 + lives m 3 + Y + F)
        = lives (k1 + m + k2 + 1) 3 + Y + F := by
      simp only [lives, replicate_add]; abel
    rw [e1] at a; rw [e2] at b; rw [e3] at c
    exact ht _ _ _ a (ht _ _ _ b c)
  exact ⟨x, hx, key x hx, key⟩

theorem clash_escape_D_raise (ht : Transitive' R) (h : Escape R (-1)) (hD : NonSadism R) (hP : Raise R) : False := by
  obtain ⟨k, hk, h1⟩ := h 1 0 0 one_pos (by intro w hw; simp at hw)
  have h2 := hP k 3 1 hk (by norm_num)
  have h3 := hD 0 (lives k 1) (lives 1 (-1)) (good_lives (by norm_num)) (bad_lives (by norm_num)) (lives_ne hk) (lives_ne one_pos)
  simp only [add_zero] at h1 h3
  exact h2.2 (ht _ _ _ h3 h1)

theorem clash_escape_D_B (ht : Transitive' R) (h : Escape R (-1)) (hD : NonSadism R) (hB : BadAddition R) : False := by
  obtain ⟨k, hk, h1⟩ := h 2 0 0 two_pos (by intro w hw; simp at hw)
  have h2 := hD 0 (lives k 3) (lives 1 (-1)) (good_lives (by norm_num)) (bad_lives (by norm_num)) (lives_ne hk) (lives_ne one_pos)
  have h3 := hB (lives 1 (-1)) (-1) (by norm_num)
  have e : ({-1} : Pop) + lives 1 (-1) = lives 2 (-1) := by rw [single]; simp only [lives, ← replicate_add]
  simp only [add_zero] at h1 h2; rw [e] at h3
  exact h3.2 (ht _ _ _ h1 h2)

theorem clash_escape_M_B (hr : Reflexive' R) (ht : Transitive' R) (h : Escape R (-1)) (hM : MereAddition R) (hB : BadAddition R) : False := by
  obtain ⟨k, hk, h1⟩ := h 1 0 0 one_pos (by intro w hw; simp at hw)
  have h2 := mere_many hr ht hM (lives k 3) 0 (good_lives (by norm_num))
  have h3 := hB 0 (-1) (by norm_num)
  simp only [add_zero, single] at h1 h2 h3
  exact h3.2 (ht _ _ _ h1 h2)

theorem clash_escape_W_raise (ht : Transitive' R) (h : ∀ z : ℤ, z < 0 → Escape R z) (hW : ReverseQuality R) (hP : Raise R) : False := by
  obtain ⟨n, u, y, hy, huy, hn, hw⟩ := hW
  obtain ⟨k, hk, h1⟩ := h u (by omega) n 0 0 hn (by intro w hw; simp at hw)
  have h2 := hw (lives k (-1)) (lives_ne hk) (within_lives (by omega) (by omega))
  have h3 := hP k 3 (-1) hk (by norm_num)
  simp only [add_zero] at h1
  exact h3.2 (ht _ _ _ h2 h1)

theorem clash_N_M_O_raise (hr : Reflexive' R) (ht : Transitive' R) (hN : Priority R) (hM : MereAddition R) (hO : NoCompensation R) (hP : Raise R) : False := by
  obtain ⟨x, hx, h⟩ := hO
  obtain ⟨u, k, hu, hl⟩ := lift hr ht hN 1 x 3 (by omega)
  have a := h 0 (lives k u) (good_lives (by omega))
  have b := hl u le_rfl 0
  have c := hP (k + 1) 3 1 (by omega) (by norm_num)
  have d := mere_many hr ht hM (lives (k + 1) 1) 0 (good_lives (by norm_num))
  have e1 : ({x} : Pop) + lives k u + 0 = lives k u + lives 1 x + 0 := by rw [single]; abel
  have e2 : lives k 3 + lives 1 3 + 0 = lives (k + 1) 3 := by simp only [lives, ← replicate_add, add_zero]
  rw [e1] at a; rw [e2] at b; simp only [add_zero] at a b d
  exact c.2 (ht _ _ _ d (ht _ _ _ a b))

theorem clash_N_M_O_X (hr : Reflexive' R) (ht : Transitive' R) (hN : Priority R) (hM : MereAddition R) (hO : NoCompensation R) (hX : Existence R) : False := by
  obtain ⟨x, hx, h⟩ := hO
  obtain ⟨Y, hY, hYb⟩ := hX
  obtain ⟨u, k, hu, hl⟩ := lift hr ht hN 1 x 3 (by omega)
  have a := h 0 (lives k u + Y) (by
    intro w hw; rcases mem_add.1 hw with hw | hw
    · rw [eq_of_mem_replicate hw]; omega
    · exact hY w hw)
  have b := hl u le_rfl Y
  have d := mere_many hr ht hM (lives k 3 + lives 1 3) Y (by
    intro w hw; rcases mem_add.1 hw with hw | hw <;> rw [eq_of_mem_replicate hw] <;> norm_num)
  have e1 : ({x} : Pop) + (lives k u + Y) + 0 = lives k u + lives 1 x + Y := by rw [single]; abel
  rw [e1] at a
  exact hYb.2 (ht _ _ _ a (ht _ _ _ b d))

/-! ## Clashes that use separability -/

/-- Very high lives beat any number of lives at level 3, in the presence of any others. -/
def Dominates (R : Pop → Pop → Prop) : Prop :=
  ∀ u0 : ℤ, ∃ (H : Pop), (∀ w ∈ H, u0 ≤ w ∧ 4 ≤ w) ∧ ∃ M0 : ℕ, ∀ M, M0 ≤ M → ∀ F : Pop, R (H + F) (lives M 3 + F)

theorem raise_bg (hS : Separable R) (hP : Raise R) (ht : Transitive' R) (hr : Reflexive' R) (n : ℕ) (x y : ℤ) (h : y ≤ x) (F : Pop) :
    R (lives n x + F) (lives n y + F) := by
  rw [hS]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hr 0
  rcases eq_or_lt_of_le h with rfl | h
  · exact hr _
  · exact (hP n x y hn h).1

theorem dominates_of_Q (hr : Reflexive' R) (ht : Transitive' R) (hS : Separable R) (hP : Raise R) (hQ : Quality R) : Dominates R := by
  obtain ⟨n, u, y, hy, hyu, hn, h⟩ := hQ
  intro u0
  refine ⟨lives n (max u u0), fun w hw => ?_, 1, fun M hM F => ?_⟩
  · rw [eq_of_mem_replicate hw]; exact ⟨le_max_right _ _, by have := le_max_left u u0; omega⟩
  · exact ht _ _ _ (raise_bg hS hP ht hr n _ u (le_max_left _ _) F)
      ((hS _ _ F).2 (h (lives M 3) (lives_ne (by omega)) (within_lives (by norm_num) hy)))

theorem dominates_of_V (hr : Reflexive' R) (ht : Transitive' R) (hS : Separable R) (hP : Raise R) (hN : Priority R) (hV : VeryQuality R) : Dominates R := by
  obtain ⟨n, u, y, m, x, hy, hyu, hn, hm, hx, h⟩ := hV
  obtain ⟨u', k, hu', hl⟩ := lift hr ht hN m x 3 (by omega)
  intro u0
  refine ⟨lives n (max u u0) + lives k (max u' u0), fun w hw => ?_, k + m + 1, fun M hM F => ?_⟩
  · have := le_max_left u u0; have := le_max_right u u0
    have := le_max_left u' u0; have := le_max_right u' u0
    rcases mem_add.1 hw with hw | hw <;> rw [eq_of_mem_replicate hw] <;> constructor <;> omega
  · have a := raise_bg hS hP ht hr n _ u (le_max_left u u0) (lives k (max u' u0) + F)
    have b := (hS _ _ (lives k (max u' u0) + F)).2 (h (lives (M - (k + m)) 3) (lives_ne (by omega)) (within_lives (by norm_num) hy))
    have c := hl _ (le_max_left u' u0) (lives (M - (k + m)) 3 + F)
    have e1 : lives (M - (k + m)) 3 + lives m x + (lives k (max u' u0) + F)
        = lives k (max u' u0) + lives m x + (lives (M - (k + m)) 3 + F) := by abel
    have e2 : lives k 3 + lives m 3 + (lives (M - (k + m)) 3 + F) = lives M 3 + F := by
      have : M = k + m + (M - (k + m)) := by omega
      conv_rhs => rw [this]
      simp only [lives, replicate_add]; abel
    rw [e1] at b; rw [e2] at c; rw [add_assoc]
    exact ht _ _ _ a (ht _ _ _ b c)

theorem level (hE : Equality R) (H : Pop) (a b : ℤ) (hab : a < b) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → Better R (lives (card H + N) b) (H + lives N a) := by
  refine ⟨(H.sum - card H * b).toNat + 1, fun N hN => hE _ _ _ (by simp) ?_⟩
  simp only [sum_add, sum_replicate, nsmul_eq_mul]; push_cast
  have h1 := Int.self_le_toNat (H.sum - card H * b)
  have h2 : (((H.sum - card H * b).toNat : ℕ) : ℤ) + 1 ≤ N := by exact_mod_cast hN
  nlinarith

/-- With Dominates, Mere Addition is impossible. -/
theorem clash_dom_M (hr : Reflexive' R) (ht : Transitive' R) (hE : Equality R) (hD : Dominates R) (hM : MereAddition R) : False := by
  obtain ⟨H, hH, M0, h⟩ := hD 4
  obtain ⟨N0, hL⟩ := level hE H 1 2 (by norm_num)
  have a := hL (N0 + M0 + 1) (by omega)
  have b := mere_many hr ht hM (lives (N0 + M0 + 1) 1) H (good_lives (by norm_num))
  have c := h (card H + (N0 + M0 + 1)) (by omega) 0
  have d := raise_of_equality hE (card H + (N0 + M0 + 1)) 3 2 (by omega) (by norm_num)
  rw [add_comm] at b; simp only [add_zero] at c
  exact d.2 (ht _ _ _ a.1 (ht _ _ _ b c))

/-- The separable form of the sixth theorem. -/
theorem clash_dom_D (hr : Reflexive' R) (ht : Transitive' R) (hE : Equality R) (hN : Priority R) (hdom : Dominates R) (hD : NonSadism R) : False := by
  obtain ⟨u, k, hu, hl⟩ := lift hr ht hN 1 (-1) 3 (by norm_num)
  obtain ⟨H, hH, M0, h⟩ := hdom 4
  obtain ⟨N0, hL⟩ := level hE (H + lives k u) 1 2 (by norm_num)
  set N := N0 + M0 + 1 with hNdef
  have a := hL N (by omega)
  have b := hD (H + lives k u) (lives N 1) (lives 1 (-1)) (good_lives (by norm_num)) (bad_lives (by norm_num)) (lives_ne (by omega)) (lives_ne one_pos)
  have c := hl u le_rfl H
  have d := h (card H + N - 1) (by omega) (lives k 3 + lives 1 3)
  have f := raise_of_equality hE (card (H + lives k u) + N) 3 2 (by omega) (by norm_num)
  have e1 : lives N 1 + (H + lives k u) = H + lives k u + lives N 1 := by abel
  have e2 : lives 1 (-1) + (H + lives k u) = lives k u + lives 1 (-1) + H := by abel
  have e3 : lives k 3 + lives 1 3 + H = H + (lives k 3 + lives 1 3) := by abel
  have e4 : lives (card H + N - 1) 3 + (lives k 3 + lives 1 3) = lives (card (H + lives k u) + N) 3 := by
    simp only [lives, ← replicate_add, card_add, card_replicate]; congr 1; omega
  rw [e1, e2] at b; rw [e3] at c; rw [e4] at d
  exact f.2 (ht _ _ _ a.1 (ht _ _ _ b (ht _ _ _ c d)))

/-- E, N and W under separability: many mildly bad lives beat some good lives plus fewer mildly bad ones. -/
theorem mild_crowd (hr : Reflexive' R) (ht : Transitive' R) (hS : Separable R) (hE : Equality R) (hN : Priority R) (hW : ReverseQuality R) :
    ∃ (k n : ℕ), 0 < k ∧ 0 < n ∧ ∃ K0 : ℕ, ∀ K, K0 ≤ K → Better R (lives (k + K) (-1)) (lives k 3 + lives n (-1)) := by
  obtain ⟨n, v, y, hy, hvy, hn, hw⟩ := hW
  obtain ⟨u, k, hu, hl⟩ := lift hr ht hN n v (-1) (by omega)
  obtain ⟨u1, k1, hu1, hl1⟩ := lift hr ht hN 1 0 3 (by norm_num)
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exfalso
      have a := hl u le_rfl 0
      have b := raise_of_equality hE n (-1) v hn (by omega)
      have c := hw (lives n (-1)) (lives_ne hn) (within_lives (by omega) (by omega))
      -- lifting for free is impossible
      have a' : R (lives n v) (lives n (-1)) := by simpa using a
      exact b.2 a'
    · exact hk
  obtain ⟨K0, hL⟩ := level hE (lives k u) (-2) (-1) (by norm_num)
  refine ⟨k, n, hk, hn, K0 + 1, fun K hK => ?_⟩
  have a := hL K (by omega)
  have b := (hS _ _ (lives k u)).2 (hw (lives K (-2)) (lives_ne (by omega)) (within_lives (by omega) (by omega)))
  have c := hl u le_rfl 0
  rw [card_replicate, add_comm (lives k u)] at a
  rw [add_comm (lives n v)] at b
  simp only [add_zero] at c
  exact ⟨ht _ _ _ a.1 (ht _ _ _ b c), fun h => a.2 (ht _ _ _ (ht _ _ _ b c) h)⟩

theorem clash_SENW_B (hr : Reflexive' R) (ht : Transitive' R) (hS : Separable R) (hE : Equality R) (hN : Priority R) (hW : ReverseQuality R) (hB : BadAddition R) : False := by
  obtain ⟨k, n, hk, hn, K0, h⟩ := mild_crowd hr ht hS hE hN hW
  have a := h (n + K0) (by omega)
  have b := (hS _ _ (lives n (-1))).2 (raise_of_equality hE k 3 (-1) hk (by norm_num)).1
  have c := bad_many hr ht hB K0 (-1) (by norm_num) (lives k (-1) + lives n (-1))
  have e : lives K0 (-1) + (lives k (-1) + lives n (-1)) = lives (k + (n + K0)) (-1) := by
    simp only [lives, ← replicate_add]; congr 1; omega
  rw [e] at c
  exact a.2 (ht _ _ _ b c)

theorem clash_SENW_D (hr : Reflexive' R) (ht : Transitive' R) (hS : Separable R) (hE : Equality R) (hN : Priority R) (hW : ReverseQuality R) (hD : NonSadism R) : False := by
  obtain ⟨k, n, hk, hn, K0, h⟩ := mild_crowd hr ht hS hE hN hW
  have a := h (n + K0) (by omega)
  have b := hD (lives n (-1)) (lives k 3) (lives (k + K0) (-1)) (good_lives (by norm_num)) (bad_lives (by norm_num)) (lives_ne hk) (lives_ne (by omega))
  have e : lives (k + K0) (-1) + lives n (-1) = lives (k + (n + K0)) (-1) := by
    simp only [lives, ← replicate_add]; congr 1; omega
  rw [e] at b
  exact a.2 b

theorem clash_SENW_dom (hr : Reflexive' R) (ht : Transitive' R) (hS : Separable R) (hE : Equality R) (hN : Priority R) (hW : ReverseQuality R) (hdom : Dominates R) : False := by
  obtain ⟨n, v, y, hy, hvy, hn, hw⟩ := hW
  obtain ⟨u, k, hu, hl⟩ := lift hr ht hN n v 3 (by omega)
  obtain ⟨H, hH, M0, h⟩ := hdom 4
  obtain ⟨K0, hL⟩ := level hE (H + lives k u) (-2) (-1) (by norm_num)
  set K := K0 + n + M0 + 1 with hK
  have a := hL K (by omega)
  have b := (hS _ _ (H + lives k u)).2 (hw (lives K (-2)) (lives_ne (by omega)) (within_lives (by omega) (by omega)))
  have c := hl u le_rfl H
  have d := h (card H + K - n) (by omega) (lives k 3 + lives n 3)
  have f := raise_of_equality hE (card (H + lives k u) + K) 3 (-1) (by omega) (by norm_num)
  have e1 : lives K (-2) + (H + lives k u) = H + lives k u + lives K (-2) := by abel
  have e2 : lives n v + (H + lives k u) = lives k u + lives n v + H := by abel
  have e3 : lives k 3 + lives n 3 + H = H + (lives k 3 + lives n 3) := by abel
  have e4 : lives (card H + K - n) 3 + (lives k 3 + lives n 3) = lives (card (H + lives k u) + K) 3 := by
    simp only [lives, ← replicate_add, card_add, card_replicate]; congr 1; omega
  rw [e1, e2] at b; rw [e3] at c; rw [e4] at d
  exact f.2 (ht _ _ _ a.1 (ht _ _ _ b (ht _ _ _ c d)))

theorem clash_S_N_D_O_X (hr : Reflexive' R) (ht : Transitive' R) (hS : Separable R) (hN : Priority R) (hD : NonSadism R) (hO : NoCompensation R) (hX : Existence R) : False := by
  obtain ⟨x, hx, hesc, _⟩ := escape_of_nocomp hr ht hN hO
  obtain ⟨Y, hY, hYb⟩ := hX
  obtain ⟨k, hk, a⟩ := hesc 1 Y 0 one_pos hY
  have b := hD Y (lives k 3) (lives 1 x) (good_lives (by norm_num)) (bad_lives hx) (lives_ne hk) (lives_ne one_pos)
  simp only [add_zero] at a
  have c := ht _ _ _ a b
  apply hYb.2
  rw [← hS 0 Y (lives 1 x)]
  simpa [add_comm] using c

end MoralMap
