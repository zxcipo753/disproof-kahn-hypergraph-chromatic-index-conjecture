module

public import KahnDisproof.Counting

@[expose] public section

/-!
The deletion estimate uses the word-resampling identity. Centering
each indicator after multiplying by four keeps the column means
integral. Cross terms vanish and the diagonal terms give the exact
binomial variance. Each discarded label removes at most three incidences.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Gadget

open Tests Ports
variable {q : ℕ}

def mass (f : Fin 4 → Bool) : ℚ := ∑ x, (mark (f x = true) : ℚ)
def centered (f : Fin 4 → Bool) (x : Fin 4) : ℚ :=
  4 * (mark (f x = true) : ℚ) - mass f

theorem centered_zero (f : Fin 4 → Bool) : ∑ x, centered f x = 0 := by
  simp only [centered, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mass]
  norm_num

theorem centered_square (f : Fin 4 → Bool) :
    ∑ x, (centered f x) ^ 2 = 4 * mass f * (4 - mass f) := by
  have he (x : Fin 4) : centered f x ^ 2 =
      (16 - 8 * mass f) * (mark (f x = true) : ℚ) + mass f ^ 2 := by
    unfold centered
    cases f x
    · simp
    · simp; ring
  simp only [he, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (16 - 8 * mass f) * mass f + _ = _
  push_cast
  ring

theorem covariance (f : Fin 4 → Bool) (i j : Fin q) :
    ∑ w : Word q, centered f (w i) * centered f (w j) =
      if j = i then (4 : ℚ) ^ q * (mass f * (4 - mass f)) else 0 := by
  have he := sum_update i (fun w => centered f (w i) * centered f (w j))
  rw [nsmul_eq_mul] at he
  push_cast at he
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl]
    simp_rw [← pow_two]
    simp only [Function.update_self, ← pow_two, sum_const, card_univ, word_card,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at he
    rw [centered_square] at he
    linarith only [he]
  · rw [ite_eq_right h]
    simp only [Function.update_self, Function.update_of_ne h, ← sum_mul,
      centered_zero, zero_mul, sum_const_zero] at he
    linarith only [he]

theorem variance_scaled (f : Fin 4 → Bool) (q : ℕ) :
    ∑ w : Word q, (4 * ((positions w f).card : ℚ) - q * mass f) ^ 2 =
      q * ((4 : ℚ) ^ q * (mass f * (4 - mass f))) := by
  have dev (w : Word q) : 4 * ((positions w f).card : ℚ) - q * mass f =
      ∑ i, centered f (w i) := by
    unfold positions centered
    rw [← mark_sum, Nat.cast_sum, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have expandW (w : Word q) :
      (∑ i, centered f (w i)) ^ 2 = ∑ i, ∑ j, centered f (w i) * centered f (w j) := by
    rw [pow_two, sum_mul]
    simp_rw [mul_sum]
  simp_rw [dev, expandW]
  rw [sum_comm]
  calc
    _ = ∑ i : Fin q, ∑ j : Fin q,
        if j = i then (4 : ℚ) ^ q * (mass f * (4 - mass f)) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => covariance f i j
    _ = _ := by simp

theorem variance_exact (f : Fin 4 → Bool) (q : ℕ) :
    let p := mass f / 4
    ∑ w : Word q, (((positions w f).card : ℚ) - q * p) ^ 2 =
      q * p * (1 - p) * (4 : ℚ) ^ q := by
  dsimp only
  have he (w : Word q) : (((positions w f).card : ℚ) - q * (mass f / 4)) ^ 2 =
      (4 * ((positions w f).card : ℚ) - q * mass f) ^ 2 * (1 / 16) := by ring
  simp_rw [he]
  rw [← sum_mul, variance_scaled]
  ring

theorem variance (f : Fin 4 → Bool) (q : ℕ) :
    ∑ w : Word q, (4 * ((positions w f).card : ℚ) - q * mass f) ^ 2 ≤
      q * (4 * (4 : ℚ) ^ q) := by
  rw [variance_scaled, mul_comm (4 : ℚ) (4 ^ q)]
  have h : mass f * (4 - mass f) ≤ 4 := by nlinarith [sq_nonneg (mass f - 2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)

theorem tail (hq : 2 ≤ q) (f : Fin 4 → Bool) (hf : 1 ≤ mass f) :
    q * (∑ w : Word q, mark (8 * (positions w f).card < q)) ≤ 16 * 4 ^ q := by
  let I := fun w : Word q => mark (8 * (positions w f).card < q)
  have hp : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have each (w : Word q) :
      (I w : ℚ) * (q / 2 : ℚ) ^ 2 ≤
      (4 * ((positions w f).card : ℚ) - q * mass f) ^ 2 := by
    unfold I
    by_cases h : 8 * (positions w f).card < q
    · rw [mark_of h, Nat.cast_one, one_mul]
      have ha : 8 * ((positions w f).card : ℚ) < q := by exact_mod_cast h
      have hh := mul_le_mul_of_nonneg_left hf hp.le
      have hd : (q / 2 : ℚ) ≤ q * mass f - 4 * (positions w f).card := by linarith
      rw [← neg_sq (4 * ((positions w f).card : ℚ) - q * mass f), neg_sub]
      exact pow_le_pow_left₀ (by positivity) hd 2
    · rw [mark_not h, Nat.cast_zero, zero_mul]
      exact sq_nonneg _
  have ht := (sum_le_sum (s := univ) fun w _ => each w).trans (variance f q)
  rw [← sum_mul, ← Nat.cast_sum] at ht
  have hh : (q : ℚ) * (∑ w, I w : ℕ) ≤ 16 * (4 : ℚ) ^ q := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [ht]
  exact_mod_cast hh

theorem active_column : ∀ s b, ∃ x, coefficient s b x = true := by decide +kernel

theorem mass_lower (s : Slot) (b : Bool) : 1 ≤ mass (coefficient s b) := by
  obtain ⟨x,hx⟩ := active_column s b
  have h := one_term (fun y => mark (coefficient s b y = true)) x
  rw [mark_of hx] at h
  unfold mass
  exact_mod_cast h

def trim (q : ℕ) : Keep q := fun n => decide (q ≤ 8 * (selected n).card)

theorem trim_retained (q : ℕ) : retained (trim q) := by
  intro n hn
  simp only [trim, hn, card_univ, Fintype.card_fin, decide_eq_true_eq]
  omega

theorem loss_position (hq : 2 ≤ q) (s : Slot) (t : Fin 17) (b : Bool) :
    ∑ w : Word q, loss (trim q) ((w,s),t,b) ≤ 48 * 4 ^ q := by
  let f := coefficient s b
  have each (w : Word q) :
      loss (trim q) ((w,s),t,b) ≤ 3 * q * mark (8 * (positions w f).card < q) := by
    unfold loss
    rw [group_size, group_size, ite_eq_left (show full q ((w,s),t,b) = true from rfl)]
    simp only [trim, selected_eq, decide_eq_true_eq]
    have hu : (positions w f).card ≤ q := by
      simpa only [card_univ, Fintype.card_fin] using card_le_card (subset_univ (positions w f))
    by_cases h : 8 * (positions w f).card < q
    · rw [mark_of h, mul_one]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hu)
    · rw [mark_not h, mul_zero, ite_eq_left (le_of_not_gt h), Nat.sub_self]
  apply (sum_le_sum (s := univ) fun w _ => each w).trans
  rw [← mul_sum, mul_assoc]
  have := tail hq f (mass_lower s b)
  omega

theorem total_deficit (hq : 2 ≤ q) : 3 * (∑ n, loss (trim q) n) ≤ 122400 * 4 ^ q := by
  let F := fun (w : Word q) (s : Slot) (u : Fin 17 × Bool) => loss (trim q) ((w,s),u)
  have each (s : Slot) (u : Fin 17 × Bool) : ∑ w, F w s u ≤ 48 * 4 ^ q :=
    loss_position hq s u.1 u.2
  have h := sum_le_sum (s := (univ : Finset Slot)) fun s _ =>
    sum_le_sum (s := univ) fun u _ => each s u
  have hswap (s : Slot) : ∑ u, ∑ w, F w s u = ∑ w, ∑ u, F w s u := sum_comm
  simp only [hswap, sum_const, smul_eq_mul, card_univ, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, Slot, Fintype.card_sum] at h
  rw [sum_comm] at h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact (Nat.mul_le_mul_left 3 h).trans (by omega)

theorem trimmed_bound (hq : 2 ≤ q) {a : ℕ} (hc : HasProperEdgeColoring (graph (trim q)) a) :
    247737604 * (3*q) ≤ 247737603 * (a + 97) :=
  gap_bound hq (trim q) 97 ((total_deficit hq).trans (by omega)) hc

end KahnDisproof.Gadget
