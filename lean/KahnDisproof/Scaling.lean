module

public import KahnDisproof.DigitCount
public import KahnDisproof.Regularize

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Digit

open Petersen Ports

variable {D d u q m r b k : ℕ}

theorem weights (hd : 3 ≤ D) :
    ∃ q, 1 ≤ q ∧ q ≤ D ∧ ∃ h : Fin q → Bool,
      (∑ i, units (h i)) = D ∧ (∑ i, (h i).toNat) = D / 3 := by
  let p := D / 3
  let q := p + D % 3
  have hq : p ≤ q := Nat.le_add_right _ _
  let h := fun i : Fin q => decide (i.val < p)
  have hp : (∑ i, (h i).toNat) = p := by
    have eq (i : Fin q) : (h i).toNat = mark (i.val < p) := by
      by_cases hh : i.val < p <;> simp [h,hh]
    have he : univ.filter (fun i : Fin q => i.val < p) = univ.map (Fin.castLEEmb hq) := by
      ext i
      constructor
      · intro hi
        exact mem_map.mpr ⟨⟨i.val,(mem_filter.mp hi).2⟩,mem_univ _,Fin.ext rfl⟩
      · intro hi
        obtain ⟨j,_,rfl⟩ := mem_map.mp hi
        exact mem_filter.mpr ⟨mem_univ _,j.isLt⟩
    simp_rw [eq]
    rw [mark_sum,he,card_map,card_univ,Fintype.card_fin]
  refine ⟨q,by unfold q p; omega,by unfold q p; omega,h,?_,hp⟩
  have he (b : Bool) : units b = 2 * b.toNat + 1 := by cases b <;> decide
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum,hp,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  unfold q p
  omega

def radix (d D : ℕ) := ⌈(D : ℝ) ^ ((1 : ℝ) / d)⌉₊

theorem addresses (hd : 1 ≤ d) (q : ℕ) : Nonempty (Addr q d (radix d q)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  have hh : (d : ℝ) ≠ 0 := by positivity
  have he : (q : ℝ) ≤ (radix d q : ℝ) ^ d := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / d))
      (Nat.le_ceil _) d)
    rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ hh,Real.rpow_one]
  exact_mod_cast he

theorem radix_mono (hq : q ≤ D) : radix d q ≤ radix d D :=
  Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hq) (by positivity))

theorem cost (_hd : 1 ≤ d) (hD : 3 ≤ D) (hu : 1 ≤ u) (huD : u ≤ D)
    (hr : r * u ≤ D + u - 1) (hk : b * D ≤ k)
    (he : D / 3 ≤ 1656401 * d * 4 ^ (d-1) * ((k + 9 * 4 * r * (k - b * D)) - b * D)) :
    400000000 * d * 4 ^ (d-1) * (b * D) + u ≤ 400000000 * d * 4 ^ (d-1) * k := by
  let T := d * 4 ^ (d-1) * (k - b * D)
  have heq : (k + 9 * 4 * r * (k - b * D)) - b * D =
      (1 + 36 * r) * (k - b * D) := by rw [add_mul, one_mul, show 9 * 4 * r = 36 * r by ring]; omega
  rw [heq] at he
  have hb : D / 3 ≤ 1656401 * T * (1 + 36 * r) := by
    unfold T
    exact he.trans_eq (by ring)
  have ht : 0 < T := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero,zero_mul] at hb; omega
  have hc : u ≤ 400000000 * T := by
    by_cases hx : D < 60
    · omega
    have hp : 5 * D ≤ 16 * (D / 3) := by omega
    have hw : (1 + 36 * r) * u ≤ 73 * D := by
      rw [add_mul,one_mul,mul_assoc]
      omega
    have h₁ := Nat.mul_le_mul_right u (hp.trans (Nat.mul_le_mul_left 16 hb))
    have h₂ := Nat.mul_le_mul_left (16 * (1656401 * T)) hw
    apply Nat.le_of_mul_le_mul_left _ (show 0 < D by omega)
    linarith only [h₁,h₂,Nat.zero_le (T * D)]
  unfold T at hc
  have hsub : b * D + (k - b * D) = k := Nat.add_sub_of_le hk
  have h := congrArg (fun n => 400000000 * d * 4 ^ (d-1) * n) hsub
  linarith only [h,hc]

theorem order (a : Addr q d m) (hd : 1 ≤ d) (hD : 3 ≤ D) (hq : q ≤ D) :
    9 * D * (Fintype.card (Vert a) + 12 * Fintype.card (N d m) * D ^ 2) ≤
      200000 * d * D ^ 3 * count d m := by
  have h₁ : Fintype.card (Lamp a) ≤ q * count d m * 15 := by
    rw [← lamps_count a]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h₂ : Fintype.card (N d m) = ((30 * d + 10) * count d m) * (17 * 2) := by
    rw [Fintype.card_prod,port_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have h₃ : Fintype.card (Vert a) =
      (1510 * d + 510) * count d m + ((30 * d + 10) * count d m + Fintype.card (Lamp a)) := by
    rw [Fintype.card_sum,site_card,Fintype.card_sum,port_card]
  rw [h₂,h₃]
  have hD₂ : 1 ≤ D ^ 2 := one_le_pow₀ (by omega)
  have h₄ : 1 ≤ d * D ^ 2 := one_le_mul_of_one_le_of_one_le hd hD₂
  have h₅ := Nat.mul_le_mul_left d hD₂
  have h₆ : q ≤ d * D ^ 2 :=
    hq.trans ((show D ≤ D ^ 2 by nlinarith).trans (Nat.le_mul_of_pos_left _ hd))
  have h₇ := Nat.mul_le_mul_right (D ^ 2) hd
  have hx : Fintype.card (Vert a) + 12 * Fintype.card (N d m) * D ^ 2 ≤
      18395 * d * D ^ 2 * count d m := by
    rw [h₂,h₃]
    linarith only [h₁,Nat.mul_le_mul_right (count d m) h₄,Nat.mul_le_mul_right (count d m) h₅,
      Nat.mul_le_mul_right (count d m) h₆,Nat.mul_le_mul_right (count d m) h₇]
  rw [h₂,h₃] at hx
  apply (Nat.mul_le_mul_left (9 * D) hx).trans
  linarith only [Nat.zero_le (d * D ^ 3 * count d m)]

end KahnDisproof.Digit
