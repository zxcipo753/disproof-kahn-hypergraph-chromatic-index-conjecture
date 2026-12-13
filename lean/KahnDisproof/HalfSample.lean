module

public import KahnDisproof.HalfMoments

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Cubic

variable {b n : ℕ}

theorem union_bound (hb : 1 ≤ b) :
    (4 : ℝ) ^ b * Real.exp (-3*(b : ℝ)/2) < 1 := by
  have h₀ := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3/4)
  have h₁ : (4 : ℝ) < Real.exp (3/2) := by
    rw [show (3 : ℝ)/2 = 3/4 + 3/4 by norm_num,Real.exp_add]
    nlinarith
  rw [show (-3 : ℝ)*b/2 = -(b*(3/2 : ℝ)) by ring,Real.exp_neg,← div_eq_mul_inv,
    div_lt_one (Real.exp_pos _),Real.exp_nat_mul]
  exact pow_lt_pow_left₀ h₁ (by norm_num) (by omega)

theorem sample (hb : 1 ≤ b) :
    ∃ S : Fin (300*b) → Half b, ∀ P, Balanced P →
      (↑(300*b : ℕ) : ℝ) * Real.sqrt b ≤ 10 * ∑ j, |delta P (S j)| := by
  let T := univ.filter (Balanced (b := b))
  let p := fun _ : Half b => (1 : ℝ) / Fintype.card (Half b)
  let inc := fun (P : Finset (U b)) (_ : Fin (300*b)) (S : Half b) =>
    -(|delta P S| / (10 * Real.sqrt b))
  let base := fun _ : Finset (U b) => (↑(300*b : ℕ) : ℝ) / 100
  have hp (S) : 0 ≤ p S := by unfold p; positivity
  have hc := half_pos b
  have hs : ∑ S, p S = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul]; exact mul_one_div_cancel hc.ne'
  have ht : (T.card : ℝ) * Real.exp (-3*(b : ℝ)/2) < 1 := by
    apply lt_of_le_of_lt _ (union_bound hb)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have h := card_le_univ T
    rw [Fintype.card_finset,Fintype.card_fin,pow_mul] at h
    exact_mod_cast (show T.card ≤ 4 ^ b from h)
  have bound (P) (h : P ∈ T) :
      Real.exp (base P) * (∏ i, ∑ S, p S * Real.exp (inc P i S)) ≤ Real.exp (-3*(b : ℝ)/2) := by
    have he (i : Fin (300*b)) :
        (∑ S, p S * Real.exp (inc P i S)) ≤ Real.exp (-3/200) := by
      simp only [p,inc,one_div,← mul_sum,inv_mul_le_iff₀ hc]
      exact mgf P hb (mem_filter.mp h).2
    apply le_trans (mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ => sum_nonneg fun S _ => mul_nonneg (hp S) (Real.exp_pos _).le)
        (fun i _ => he i)) (Real.exp_pos _).le)
    rw [prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul,← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by unfold base; push_cast; ring))
  obtain ⟨S,hS⟩ := Draw.simultaneous p hp hs T base inc _ bound ht
  refine ⟨S,fun P h => ?_⟩
  have hr := hS P (mem_filter.mpr ⟨mem_univ _,h⟩)
  simp only [base,inc,sum_neg_distrib,← sum_div] at hr
  have hh := (lt_div_iff₀ (by positivity : 0 < 10 * Real.sqrt b)).mp
    (show (↑(300*b : ℕ) : ℝ) / 100 < (∑ j, |delta P (S j)|) / (10 * Real.sqrt b) by
      linarith only [hr])
  linarith only [hh]

def Good {I : Type} [Fintype I] (S : I → Half b) : Prop :=
  ∀ P, Balanced P → ∀ t : ℝ,
    (Fintype.card I : ℝ) * Real.sqrt b ≤ 20 * ∑ j, |hit P (S j) + t|

theorem paired (P : Finset (U b)) (S : Half b) (t : ℝ) :
    |delta P S| ≤ |hit P S + t| + |hit P (other S) + t| := by
  rw [show delta P S = (hit P S + t) - (hit P (other S) + t) by
    unfold delta; linarith only [hit_other P S]]
  exact abs_sub _ _

theorem family (hb : 1 ≤ b) (hn : n = Nat.choose (2*b) b ∨ n = 600*b) :
    ∃ S : Fin n → Half b, Good S := by
  have transport {I : Type} [Fintype I] (S : I → Half b) (hs : Good S)
      (h : Fintype.card I = n) : ∃ A : Fin n → Half b, Good A := by
    let e := (Fintype.equivFinOfCardEq h).symm
    refine ⟨fun j => S (e j),fun P hp t => ?_⟩
    rw [Equiv.sum_comp e (fun j => |hit P (S j) + t|),Fintype.card_fin,← h]
    exact hs P hp t
  rcases hn with h | h
  · refine transport (id : Half b → Half b) ?_ ((half_card b).trans h.symm)
    intro P hp t
    have hh := sum_le_sum (s := univ) fun S _ => paired P S t
    have hflip : (∑ S, |hit P (other S) + t|) = ∑ S, |hit P S + t| :=
      Equiv.sum_comp (flipHalf b) (fun S => |hit P S + t|)
    rw [sum_add_distrib,hflip] at hh
    simp only [id_eq]
    linarith only [hh,mean_deviation P hb hp,show 0 ≤ ∑ S, |hit P S + t| by positivity]
  · obtain ⟨A,hA⟩ := sample hb
    let S := fun z : Fin (300*b) × Bool => if z.2 then A z.1 else other (A z.1)
    have he : Fintype.card (Fin (300*b) × Bool) = n := by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; omega
    refine transport S ?_ he
    intro P hp t
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.sum_prod_type]
    have hpair (j : Fin (300*b)) : (∑ u : Bool, |hit P (S (j,u)) + t|) =
        |hit P (A j) + t| + |hit P (other (A j)) + t| := Fintype.sum_bool _
    simp_rw [hpair]
    push_cast
    have hh := sum_le_sum (s := univ) fun j _ => paired P (A j) t
    rw [sum_add_distrib] at hh ⊢
    have ha := hA P hp
    push_cast at ha
    linarith only [hh,ha]

end KahnDisproof.Cubic
