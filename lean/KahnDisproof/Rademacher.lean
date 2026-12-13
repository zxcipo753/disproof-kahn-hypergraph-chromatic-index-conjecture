module

public import KahnDisproof.Tests

@[expose] public section

/-!
The moment bounds use counting measure, hence no normalization factors
in the interpolation inequality. Toggling a fresh coordinate cancels
the odd terms in both binomial expansions.
-/

noncomputable section
open Finset

namespace KahnDisproof.Signs

theorem holder {X : Type} [Fintype X] (z : X → ℝ) :
    (∑ x, z x ^ 2) ^ 3 ≤ (∑ x, |z x|) ^ 2 * ∑ x, z x ^ 4 := by
  have h₁ : (∑ x, z x ^ 2) ^ 2 ≤ (∑ x, |z x|) * ∑ x, |z x| ^ 3 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => abs_nonneg _)
      (fun _ _ => by positivity) fun x _ => ?_
    exact le_of_eq (by rw [← pow_succ', show 3 + 1 = 2 * 2 by decide, pow_mul, sq_abs])
  have h₂ : (∑ x, |z x| ^ 3) ^ 2 ≤ (∑ x, z x ^ 2) * ∑ x, z x ^ 4 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => sq_nonneg _)
      (fun _ _ => by positivity) fun x _ => ?_
    rw [← pow_mul, show 3 * 2 = 2 * 3 by decide, pow_mul, sq_abs]
    exact le_of_eq (by ring)
  rcases (sum_nonneg (s := univ) fun x _ => sq_nonneg (z x)).eq_or_lt with h | h
  · rw [← h]; norm_num; positivity
  apply le_of_mul_le_mul_left _ h
  have h₃ := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
  rw [mul_pow] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (∑ x, |z x|))
  linarith only [h₃,h₄]

theorem lower {X : Type} [Fintype X] (z : X → ℝ) (V : ℝ)
    (h₂ : ∑ x, z x ^ 2 = Fintype.card X * V)
    (h₄ : ∑ x, z x ^ 4 ≤ Fintype.card X * (3 * V ^ 2)) :
    (Fintype.card X : ℝ) * Real.sqrt V ≤ Real.sqrt 3 * ∑ x, |z x| := by
  by_cases hx : Nonempty X
  · have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    have hV : 0 ≤ V := nonneg_of_mul_nonneg_right
      (h₂ ▸ (show 0 ≤ ∑ x, z x ^ 2 from sum_nonneg fun x _ => sq_nonneg _)) hX
    rcases hV.eq_or_lt with h | h
    · rw [← h, Real.sqrt_zero, mul_zero]; positivity
    have hh := (holder z).trans (mul_le_mul_of_nonneg_left h₄ (sq_nonneg _))
    rw [h₂] at hh
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hV, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card X : ℝ) * V ^ 2 by positivity)
    linarith only [hh]
  · have hz := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hx)
    rw [hz, Nat.cast_zero, zero_mul]
    positivity

open Tests
variable {q : ℕ}

def eps (A : Mask q) (i : Fin q) : ℝ := if i ∈ A then -1 else 1

def total (a : Fin q → ℝ) (s : Mask q) (A : Mask q) :=
  ∑ i ∈ s, a i * eps A i

theorem step (a : Fin q → ℝ) {i : Fin q} {s : Mask q} (hi : i ∉ s)
    (f : ℝ → ℝ) :
    2 * (∑ A, f (total a (insert i s) A)) =
      ∑ A, (f (total a s A + a i) + f (total a s A - a i)) := by
  have stable (A : Mask q) : total a s (toggle i A) = total a s A := by
    refine sum_congr rfl fun j hj => ?_
    have hn : j ≠ i := by rintro rfl; contradiction
    change a j * eps (symmDiff A {i}) j = _
    simp [eps,mem_symmDiff,hn]
  have flip (A : Mask q) : eps (toggle i A) i = -eps A i := by
    change eps (symmDiff A {i}) i = _
    by_cases h : i ∈ A <;> simp [eps,mem_symmDiff,h]
  have add (A : Mask q) : total a (insert i s) A = a i * eps A i + total a s A :=
    sum_insert hi
  rw [two_mul]
  conv_lhs => rhs; rw [← Equiv.sum_comp (toggle i) (fun A => f (total a (insert i s) A))]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  rw [add, add, stable, flip]
  by_cases h : i ∈ A <;> simp [eps,h,sub_eq_add_neg,add_comm]

theorem moments (a : Fin q → ℝ) (s : Mask q) :
    (∑ A, (total a s A) ^ 2) = (Fintype.card (Mask q) : ℝ) * (∑ i ∈ s, a i ^ 2) ∧
    (∑ A, (total a s A) ^ 4) ≤ (Fintype.card (Mask q) : ℝ) *
      (3 * (∑ i ∈ s, a i ^ 2) ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp [total]
  | @insert i s hi ih =>
    have h₂ := step a hi (fun x => x ^ 2)
    have h₄ := step a hi (fun x => x ^ 4)
    have e₂ (x : ℝ) : (x + a i) ^ 2 + (x - a i) ^ 2 = 2 * x ^ 2 + 2 * a i ^ 2 := by ring
    have e₄ (x : ℝ) : (x + a i) ^ 4 + (x - a i) ^ 4 =
        2 * x ^ 4 + 12 * a i ^ 2 * x ^ 2 + 2 * a i ^ 4 := by ring
    simp only [e₂,e₄,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,ih.1] at h₂ h₄
    rw [sum_insert hi]
    constructor
    · linarith only [h₂]
    · have h : 0 ≤ (Fintype.card (Mask q) : ℝ) * a i ^ 4 := by positivity
      linarith only [ih.2,h₄,h]

theorem deviation (a : Fin q → ℝ) :
    (Fintype.card (Mask q) : ℝ) * Real.sqrt (∑ i, a i ^ 2) ≤
      Real.sqrt 3 * (∑ A, |total a univ A|) :=
  lower _ _ (moments a univ).1 (moments a univ).2

end KahnDisproof.Signs
