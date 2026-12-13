module

public import KahnDisproof.Basic

@[expose] public section

/-!
The linearity test over the rational numbers. Orthogonality follows
by toggling a single position. Inversion applied to the third factor
alone turns the triple correlation into a sum of cubes.
-/

noncomputable section
open Finset

namespace KahnDisproof.Tests

abbrev Mask (q : ℕ) := Finset (Fin q)
variable {q : ℕ}

def sign (x : Bool) : ℚ := if x then -1 else 1
def u (f : Mask q → Bool) (A : Mask q) := sign (f A)
def ψ (S A : Mask q) : ℚ := (-1) ^ (S ∩ A).card
def parity (S A : Mask q) : Bool := decide (ψ S A = -1)

theorem sign_xor (a b : Bool) : sign (xor a b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

theorem sign_injective : Function.Injective sign := by
  intro a b h
  cases a <;> cases b <;> norm_num [sign] at *

theorem sign_product (a b : Bool) :
    sign a * sign b = 1 - 2 * (mark (a ≠ b) : ℚ) := by
  cases a <;> cases b <;> norm_num [sign]

theorem sign_parity (S A : Mask q) : sign (parity S A) = ψ S A := by
  have aux (n : ℕ) : (-1 : ℚ) ^ n = 1 ∨ (-1 : ℚ) ^ n = -1 := by
    induction n with
    | zero => simp
    | succ n ih => rcases ih with h | h <;> simp [pow_succ, h]
  unfold parity
  rcases aux (S ∩ A).card with h | h <;> norm_num [ψ, h, sign]

theorem psi_symm (S A : Mask q) : ψ S A = ψ A S := by rw [ψ, ψ, inter_comm]

theorem psi_prod (S A : Mask q) :
    ψ S A = ∏ i ∈ S, (if i ∈ A then (-1 : ℚ) else 1) := by
  rw [ψ, ← prod_filter, prod_const, show S.filter (fun i => i ∈ A) = S ∩ A by ext; simp]

theorem psi_add (S A B : Mask q) :
    ψ S (symmDiff A B) = ψ S A * ψ S B := by
  simp only [psi_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
    norm_num [mem_symmDiff, ha, hb]

def toggle (i : Fin q) : Equiv.Perm (Mask q) where
  toFun A := symmDiff A {i}
  invFun A := symmDiff A {i}
  left_inv A := by ext j; simp only [mem_symmDiff]; tauto
  right_inv A := by ext j; simp only [mem_symmDiff]; tauto

theorem psi_single (S : Mask q) (i : Fin q) :
    ψ S {i} = if i ∈ S then -1 else 1 := by
  rw [psi_symm, psi_prod, prod_singleton]

theorem mask_card (q : ℕ) : Fintype.card (Mask q) = 2 ^ q := by simp [Mask]

theorem character_sum (S T : Mask q) :
    ∑ A, ψ S A * ψ T A = if S = T then (2 : ℚ) ^ q else 0 := by
  split
  next h =>
    subst T
    have he (A : Mask q) : ψ S A * ψ S A = 1 := by
      rw [← sign_parity, sign_product]; simp
    simp [he]
  next h =>
    obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra! he
      exact h (Finset.ext he)
    have flip (A : Mask q) : ψ S (toggle i A) * ψ T (toggle i A) = -(ψ S A * ψ T A) := by
      change ψ S (symmDiff A {i}) * ψ T (symmDiff A {i}) = _
      rw [psi_add, psi_add, psi_single, psi_single]
      by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs, ht] at hi ⊢
    have he := Equiv.sum_comp (toggle i) (fun A => ψ S A * ψ T A)
    simp only [flip, sum_neg_distrib] at he
    linarith

theorem orthogonality (S T : Mask q) :
    (2 ^ q : ℚ)⁻¹ * ∑ A, ψ S A * ψ T A = if S = T then 1 else 0 := by
  rw [character_sum]
  split <;> simp

def uhat (f : Mask q → Bool) (S : Mask q) : ℚ :=
  (2 ^ q : ℚ)⁻¹ * ∑ A, u f A * ψ S A

theorem inversion (f : Mask q → Bool) (B : Mask q) :
    ∑ S, uhat f S * ψ S B = u f B := by
  have term (S A : Mask q) :
      ((2 ^ q : ℚ)⁻¹ * (u f A * ψ S A)) * ψ S B =
        u f A * ((2 ^ q : ℚ)⁻¹ * (ψ A S * ψ B S)) := by
    rw [psi_symm S A, psi_symm S B]; ring
  simp only [uhat, mul_sum, sum_mul, term]
  rw [sum_comm]
  simp_rw [← mul_sum, orthogonality]
  simp

theorem parseval (f : Mask q → Bool) : ∑ S, uhat f S ^ 2 = 1 := by
  calc
    _ = (2 ^ q : ℚ)⁻¹ * ∑ S, ∑ A, u f A * (uhat f S * ψ S A) := by
      rw [mul_sum]
      refine sum_congr rfl fun S _ => ?_
      have t (A : Mask q) : u f A * (uhat f S * ψ S A) = uhat f S * (u f A * ψ S A) := by ring
      simp_rw [t, ← mul_sum]
      unfold uhat
      ring
    _ = (2 ^ q : ℚ)⁻¹ * ∑ A, u f A * u f A := by
      rw [sum_comm]
      simp_rw [← mul_sum, inversion]
    _ = 1 := by
      have hu (A : Mask q) : u f A * u f A = 1 := by rw [u, sign_product]; simp
      simp [hu]

theorem convolution (f : Mask q → Bool) :
    (2 ^ q * 2 ^ q : ℚ)⁻¹ * (∑ A, ∑ B, u f A * u f B * u f (symmDiff A B)) =
      ∑ S, uhat f S ^ 3 := by
  let v := fun S A => u f A * ψ S A
  have expandAB (A B : Mask q) :
      u f A * u f B * u f (symmDiff A B) =
      ∑ S, uhat f S * (v S A * v S B) := by
    rw [← inversion f (symmDiff A B), mul_sum]
    refine sum_congr rfl fun S _ => ?_
    unfold v
    rw [psi_add]
    ring
  simp_rw [expandAB]
  have swap (A : Mask q) :
      ∑ B, ∑ S, uhat f S * (v S A * v S B) =
      ∑ S, ∑ B, uhat f S * (v S A * v S B) := sum_comm
  simp_rw [swap]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  simp_rw [← mul_sum, ← sum_mul]
  have hv : uhat f S = (2 ^ q : ℚ)⁻¹ * ∑ A, v S A := rfl
  rw [hv, mul_inv_rev]
  ring

theorem spectral_bound (f : Mask q → Bool) :
    ∃ S, (∑ T, uhat f T ^ 3) ≤ uhat f S := by
  obtain ⟨S, _, hS⟩ := exists_max_image univ (uhat f) univ_nonempty
  refine ⟨S, ?_⟩
  calc
    _ ≤ ∑ T, uhat f T ^ 2 * uhat f S := by
      refine sum_le_sum fun T hT => ?_
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (hS T hT) (sq_nonneg _)
    _ = _ := by rw [← sum_mul, parseval, one_mul]

def linearErr (f : Mask q → Bool) (A B : Mask q) :=
  mark (f (symmDiff A B) ≠ xor (f A) (f B))

theorem blr (f : Mask q → Bool) :
    ∃ S, 2 ^ q * (∑ A, mark (f A ≠ parity S A)) ≤ ∑ A, ∑ B, linearErr f A B := by
  obtain ⟨S, hs⟩ := spectral_bound f
  rw [← convolution, uhat] at hs
  have tr (A B : Mask q) : u f A * u f B * u f (symmDiff A B) =
      1 - 2 * (linearErr f A B : ℚ) := by
    unfold u linearErr
    rw [← sign_xor, mul_comm, sign_product]
  have pr (A : Mask q) :
      u f A * ψ S A = 1 - 2 * (mark (f A ≠ parity S A) : ℚ) := by
    rw [u, ← sign_parity, sign_product]
  simp only [tr, pr, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    mask_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one] at hs
  have hp : (0 : ℚ) < 2 ^ q := by positivity
  rw [inv_mul_le_iff₀ (mul_pos hp hp), mul_assoc ((2 : ℚ) ^ q) (2 ^ q),
    mul_inv_cancel_left₀ hp.ne'] at hs
  refine ⟨S, ?_⟩
  exact_mod_cast (show (2 : ℚ) ^ q * (∑ A, (mark (f A ≠ parity S A) : ℚ)) ≤
    ∑ A, ∑ B, (linearErr f A B : ℚ) by linarith only [hs])

end KahnDisproof.Tests
