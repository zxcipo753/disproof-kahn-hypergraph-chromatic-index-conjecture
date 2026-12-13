module

public import KahnDisproof.Basic

@[expose] public section

/-!
A finite product calculation shared by the two sampling arguments.
A test has an initial cost and one increment per independent draw.
A tuple for which the sum of exponentials is below one passes every test.
-/

noncomputable section
open Finset

namespace KahnDisproof.Draw

theorem quadratic {x : ℝ} (h : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
  have hp : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg h) hp)
  nlinarith [sq_nonneg (x ^ 2)]

theorem simultaneous {C Ω T : Type} [Fintype C] [DecidableEq C] [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1)
    (tests : Finset T) (base : T → ℝ) (inc : T → C → Ω → ℝ) (bound : ℝ)
    (he : ∀ t ∈ tests, Real.exp (base t) *
      (∏ i, ∑ w, p w * Real.exp (inc t i w)) ≤ bound)
    (ht : (tests.card : ℝ) * bound < 1) :
    ∃ f : C → Ω, ∀ t ∈ tests, base t + ∑ i, inc t i (f i) < 0 := by
  let mass := fun f : C → Ω => ∏ i, p (f i)
  let score := fun (t : T) (f : C → Ω) => Real.exp (base t + ∑ i, inc t i (f i))
  have hmass : ∑ f, mass f = 1 := by
    have h := Fintype.prod_sum (κ := fun _ : C => Ω) (fun _ w => p w)
    simpa only [mass, hs, prod_const_one] using h.symm
  have test (t : T) (h : t ∈ tests) : (∑ f, mass f * score t f) ≤ bound := by
    apply le_trans _ (he t h)
    rw [Fintype.prod_sum (κ := fun _ : C => Ω), mul_sum]
    refine sum_le_sum fun f _ => le_of_eq ?_
    simp only [mass, score, Real.exp_add, Real.exp_sum, prod_mul_distrib]
    ring
  by_contra! hn
  have high (f : C → Ω) : mass f ≤ ∑ t ∈ tests, mass f * score t f := by
    obtain ⟨t,h,ht'⟩ := hn f
    have hm : 0 ≤ mass f := prod_nonneg fun _ _ => hp _
    apply le_trans _ (single_le_sum (f := fun u => mass f * score u f)
      (fun _ _ => mul_nonneg hm (Real.exp_pos _).le) h)
    exact le_mul_of_one_le_right hm (Real.one_le_exp_iff.mpr ht')
  have h := sum_le_sum (s := univ) fun f _ => high f
  rw [hmass, sum_comm] at h
  have hh := h.trans (sum_le_sum test)
  rw [sum_const, nsmul_eq_mul] at hh
  exact ht.not_ge hh

end KahnDisproof.Draw
