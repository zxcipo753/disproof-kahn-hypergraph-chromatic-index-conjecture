module

public import KahnDisproof.HalfSwap

@[expose] public section

noncomputable section
open Finset

namespace KahnDisproof.Cubic

variable {b : ℕ} (P : Finset (U b))

def spread := (P.card : ℝ) * (2*(b : ℝ) - P.card)

def Balanced : Prop := b ≤ 2 * P.card ∧ 2 * P.card ≤ 3*b

set_option maxHeartbeats 800000 in
theorem moments :
    (2 * (b : ℝ) - 1) * (∑ S, delta P S ^ 2) = spread P * Fintype.card (Half b) ∧
    (2 * (b : ℝ) - 3) * (∑ S, delta P S ^ 4) =
        (3 * spread P - 4*(b : ℝ)) * ∑ S, delta P S ^ 2 := by
  have drift (f : ℝ → ℝ) (g : Half b → ℝ)
      (hg : ∀ S, g S = 2 * (((P.card : ℝ) - hit P S) * (b - hit P S) * f (delta P S + 1)
          - hit P S * ((b : ℝ) - P.card + hit P S) * f (delta P S - 1))) :
      ∑ S, g S = 0 := by
    simp_rw [hg]
    rw [← mul_sum,sum_sub_distrib,flux,sub_self,mul_zero]
  have h := drift id (fun S => spread P - (2 * (b : ℝ) - 1) * delta P S ^ 2)
    (by intro S; unfold spread delta; simp only [id_eq]; ring)
  have k := drift (fun z => z ^ 3) (fun S => spread P +
      (3 * spread P - 6*(b : ℝ) + 1) * delta P S ^ 2 - (2 * (b : ℝ) - 3) * delta P S ^ 4)
    (by intro S; unfold spread delta; ring)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at h k
  constructor <;> linarith only [h,k]

theorem variance (hb : 1 ≤ b) (hp : Balanced P) :
    3 * (b : ℝ) * (Fintype.card (Half b) : ℝ) ≤ 8 * ∑ S, delta P S ^ 2 ∧
    (∑ S, delta P S ^ 2) ≤ b * (Fintype.card (Half b) : ℝ) ∧
    (∑ S, delta P S ^ 4) ≤ 3 * (b : ℝ) * ∑ S, delta P S ^ 2 := by
  obtain ⟨h₂,h₄⟩ := moments P
  have h₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hl : (b : ℝ) ≤ 2 * (P.card : ℝ) := by exact_mod_cast hp.1
  have hu : 2 * (P.card : ℝ) ≤ 3*(b : ℝ) := by exact_mod_cast hp.2
  have hlo : 3 * (b : ℝ) ^ 2 ≤ 4 * spread P := by
    unfold spread
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have hhi : spread P ≤ (b : ℝ) ^ 2 := by
    unfold spread; nlinarith [sq_nonneg ((P.card : ℝ) - b)]
  have hn := (half_pos b).le
  have hv : 0 ≤ ∑ S, delta P S ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have ht : (0 : ℝ) < 2*(b : ℝ) - 1 := by linarith
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ ht
    linarith only [h₂,mul_le_mul_of_nonneg_right hlo hn,
      mul_nonneg (Nat.cast_nonneg b) hn]
  · apply le_of_mul_le_mul_left _ ht
    have hle : spread P ≤ (2 * (b : ℝ) - 1) * b := by nlinarith
    linarith only [h₂,mul_le_mul_of_nonneg_right hle hn]
  · by_cases h : b = 1
    · have hm : P.card = 1 := by unfold Balanced at hp; omega
      subst b
      simp only [spread,hm,Nat.cast_one] at h₄ ⊢
      linarith only [h₄,hv]
    have h' : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    have hc : 3 * spread P - 4*(b : ℝ) ≤ (2 * (b : ℝ) - 3) * (3*(b : ℝ)) := by nlinarith
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2*(b : ℝ) - 3 by linarith)
    linarith only [h₄,mul_le_mul_of_nonneg_right hc hv]

theorem mean_deviation (hb : 1 ≤ b) (hp : Balanced P) :
    (Fintype.card (Half b) : ℝ) * Real.sqrt b ≤ 5 * ∑ S, |delta P S| := by
  obtain ⟨h₁,_,h₄⟩ := variance P hb hp
  have hpos := half_pos b
  have hv : 0 < ∑ S, delta P S ^ 2 := by
    linarith only [h₁,show 0 < 3 * (b : ℝ) * (Fintype.card (Half b) : ℝ) by positivity]
  have hh := (Signs.holder (delta P)).trans (mul_le_mul_of_nonneg_left h₄ (sq_nonneg _))
  have hs : (∑ S, delta P S ^ 2) ^ 2 ≤ 3 * (b : ℝ) * (∑ S, |delta P S|) ^ 2 := by
    apply le_of_mul_le_mul_left _ hv
    linarith only [hh]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < b by positivity)
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  linarith only [h₂,hs,show 0 ≤ (b : ℝ) * (∑ S, |delta P S|) ^ 2 by positivity]

theorem mgf (hb : 1 ≤ b) (hp : Balanced P) :
    (∑ S, Real.exp (-(|delta P S| / (10 * Real.sqrt b)))) ≤
      (Fintype.card (Half b) : ℝ) * Real.exp (-3/200) := by
  have ht := sum_le_sum (s := univ) fun S _ => Draw.quadratic
    (show 0 ≤ |delta P S| / (10 * Real.sqrt b) by positivity)
  simp only [div_pow,sq_abs,mul_pow,Real.sq_sqrt (Nat.cast_nonneg b),sum_add_distrib,
    sum_sub_distrib,← sum_div, sum_const,card_univ,nsmul_eq_mul,mul_one] at ht
  have hs : (Fintype.card (Half b) : ℝ) / 50 ≤ (∑ S, |delta P S|) / (10 * Real.sqrt b) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mean_deviation P hb hp]
  have hv : (∑ S, delta P S ^ 2) / ((10 : ℝ)^2 * b) / 2 ≤
      (Fintype.card (Half b) : ℝ) / 200 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2),div_le_iff₀ (by positivity)]
    linarith only [(variance P hb hp).2.1]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-3/200)) (half_pos b).le
  linarith only [ht,hs,hv,he]

end KahnDisproof.Cubic
