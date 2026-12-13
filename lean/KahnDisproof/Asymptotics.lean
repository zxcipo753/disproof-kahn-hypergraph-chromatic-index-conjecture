module

public import KahnDisproof.Cap

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Digit

variable {d D : ℕ} {ε : ℝ}

theorem example_of_bounds (hd : 1 ≤ d) (hD : 3 ≤ D) (s t : ℝ)
    (hs : (↑(200000 * d * D ^ 3 * count d (radix d D) : ℕ) : ℝ) ≤ s)
    (ht : (400000000 : ℝ) * d * 4 ^ (d-1) * t ≤ D) : RegularExample D s t := by
  obtain ⟨_,rfl,h⟩ := shorter
  obtain ⟨V,E,fv,dv,fe,de,H,⟨h₃,hdeg,_,_,hc,_,⟨M,hm,_,he⟩,rep⟩,size⟩ :=
    h d D D hd hD (by omega) le_rfl
  obtain ⟨e,_⟩ := realized (by omega) h₃ hc
  obtain ⟨v,_⟩ := triple_nonempty h₃ e
  have hmax : HasMaxDegree H D := ⟨fun w => (hdeg w).le,v,hdeg v⟩
  refine ⟨V,E,fv,dv,fe,de,H,h₃,hdeg,(Nat.cast_le.mpr size).trans hs,
    exact_of_degree hmax ?_,?_⟩
  · exact half_cover (fun i f => f ∈ M i)
      (fun i => (assignment_bound H _).mpr (fun x y hn hx hy => hm i x hx y hy hn))
      (fun f => by rw [mark_sum,he]) (Fintype.card_fin _)
  · intro a ha
    have h₁ := ((rep 1 le_rfl).2.2 odd_one).2.1 a (rep_one.mpr ha)
    rw [one_mul] at h₁
    have h₂ : (400000000 : ℝ) * d * 4 ^ (d-1) * D + D ≤
        (400000000 : ℝ) * d * 4 ^ (d-1) * a := by exact_mod_cast h₁
    apply le_of_mul_le_mul_left _ (show 0 < (400000000 : ℝ) * d * 4 ^ (d-1) by positivity)
    linarith only [ht,h₂]

theorem exp_bound (he : 0 < ε) (hd : 1 ≤ d) (h : 1 ≤ ε * d) (hD : 3 ≤ D) :
    (↑(200000 * d * D ^ 3 * count d (radix d D) : ℕ) : ℝ) ≤
      Real.exp (200011 * (d : ℝ) * (D : ℝ) ^ ε) := by
  let x := (D : ℝ) ^ ε
  have h₀ : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hx : 1 ≤ x := Real.one_le_rpow h₀ he.le
  have hx' : (D : ℝ) ≤ Real.exp (d * x) := by
    rw [Real.exp_nat_mul]
    calc
      (D : ℝ) = (D : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (D : ℝ) ^ (ε * d) := Real.rpow_le_rpow_of_exponent_le h₀ h
      _ = x ^ d := Real.rpow_mul_natCast (by positivity) _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) _
  have hm : (radix d D : ℝ) ≤ 2 * x := by
    have h₁ := Real.rpow_le_rpow_of_exponent_le h₀
      ((div_le_iff₀ (show (0 : ℝ) < d by positivity)).mpr h)
    unfold radix
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by unfold x at *; linarith)
  have h₂ : (200000 : ℝ) * d ≤ Real.exp (200000 * (d : ℝ) * x) := by
    have hr := le_mul_of_one_le_right (show 0 ≤ (200000 : ℝ) * d by positivity) hx
    linarith [Real.add_one_le_exp (200000 * (d : ℝ) * x)]
  unfold count
  push_cast
  calc
    _ ≤ Real.exp (200000 * (d : ℝ) * x) * Real.exp (d * x) ^ 3 *
          Real.exp 4 ^ (d * radix d D) := by
      have h₄ : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
      gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      push_cast
      change _ ≤ 200011 * (d : ℝ) * x
      linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d)]

theorem subexponential : SpecGate.kahn_subexponential_linear_excess := by
  intro ε he
  let d := ⌈1 / ε⌉₊
  have hd : 1 ≤ d := Nat.ceil_pos.mpr (by positivity)
  have h : 1 ≤ ε * d := by
    rw [mul_comm]; exact (div_le_iff₀ he).mp (Nat.le_ceil _)
  refine ⟨1 / (400000000 * (d : ℝ) * 4 ^ (d-1)),by positivity,200011 * (d : ℝ),by positivity,?_⟩
  intro D hD
  apply example_of_bounds hd hD _ _ (exp_bound he hd h hD)
  rw [← mul_assoc,mul_one_div_cancel (by positivity),one_mul]

theorem variable_digits (he : 0 < ε) (he' : ε ≤ 1) (hD : 3 ≤ D) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ D ∧ radix d D ≤ ⌈Real.exp (5 / ε)⌉₊ ∧
      (d : ℝ) * 4 ^ (d-1) ≤ (D : ℝ) ^ ε := by
  have h₀ : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hlog := Real.log_pos h₀
  let t := Real.log D * ε / 5
  have ht : 0 < t := by unfold t; positivity
  let d := ⌈t⌉₊
  have hd : 1 ≤ d := Nat.ceil_pos.mpr ht
  have lo : t ≤ d := Nat.le_ceil _
  have hi : (d : ℝ) < t + 1 := Nat.ceil_lt_add_one ht.le
  refine ⟨d,hd,?_,?_,?_⟩
  · have hle : (d : ℝ) ≤ D := by
      unfold t at hi
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < D),
        mul_le_of_le_one_right hlog.le he']
    exact_mod_cast hle
  · apply Nat.ceil_mono
    rw [Real.rpow_def_of_pos (by positivity),Real.exp_le_exp,← mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (by positivity) he).mpr
    unfold t at lo
    linarith only [lo]
  · have h₁ : (d : ℝ) ≤ Real.exp (d-1 : ℝ) := by linarith [Real.add_one_le_exp (d-1 : ℝ)]
    have h₂ : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
    apply (mul_le_mul h₁ (pow_le_pow_left₀ (by norm_num) h₂ (d-1))
      (by positivity) (Real.exp_pos _).le).trans
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.rpow_def_of_pos (by positivity),Real.exp_le_exp,
      Nat.cast_sub hd,Nat.cast_one]
    unfold t at hi
    linarith only [hi]

theorem poly_bound {M : ℕ} (hd : 1 ≤ d) (hD : 3 ≤ D) (hdD : d ≤ D)
    (hm : radix d D ≤ M) (h : (d : ℝ) * 4 ^ (d-1) ≤ D) :
    200000 * d * D ^ 3 * count d (radix d D) ≤ (200004 + 3*M) * D ^ (200004 + 3*M) := by
  have hh : (4 : ℕ) ^ (d-1) ≤ D := by
    have h₁ : (4 : ℝ) ^ (d-1) ≤ D :=
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hd : 1 ≤ (d : ℝ))).trans h
    exact_mod_cast h₁
  have h₄ : 4 ^ d ≤ D ^ 3 := by
    rw [← Nat.sub_add_cancel hd, pow_succ]
    refine (Nat.mul_le_mul_right 4 hh).trans ?_
    calc D * 4 ≤ D * D ^ 2 := Nat.mul_le_mul_left D (by nlinarith)
      _ = D ^ 3 := by ring
  have h₅ : count d (radix d D) ≤ D ^ (3*M) := by
    rw [count, pow_mul, pow_mul]
    exact (Nat.pow_le_pow_left h₄ _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hm)
  calc
    _ ≤ 200000 * D * D ^ 3 * D ^ (3*M) := by gcongr
    _ = 200000 * D ^ (4 + 3*M) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

theorem polynomial : SpecGate.kahn_polynomial_size_near_linear_excess := by
  intro ε he
  let δ := min ε 1
  have hδ : 0 < δ := lt_min he zero_lt_one
  let M := ⌈Real.exp (5 / δ)⌉₊
  refine ⟨1 / 400000000,by norm_num,200004 + 3*M,?_⟩
  intro D hD
  obtain ⟨d,hd,hdD,hm,hh⟩ := variable_digits hδ (min_le_right _ _) hD
  have h₀ : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have h₁ := (Real.rpow_le_rpow_of_exponent_le h₀ (min_le_right ε 1)).trans_eq
    (Real.rpow_one _)
  apply example_of_bounds hd hD _ _ (Nat.cast_le.mpr (poly_bound hd hD hdD hm (hh.trans h₁)))
  have h₂ := hh.trans (Real.rpow_le_rpow_of_exponent_le h₀ (min_le_left ε 1))
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ (D : ℝ) ^ (1 - ε) by positivity)
  rw [← Real.rpow_add (by positivity),show ε + (1 - ε) = 1 by ring,Real.rpow_one] at h₃
  linarith only [h₃]

end KahnDisproof.Digit
