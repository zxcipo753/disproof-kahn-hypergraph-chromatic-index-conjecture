module

public import KahnDisproof.PureLoss
public import KahnDisproof.Rademacher

@[expose] public section

/-!
Subtract the prediction on the complementary mask. The colors decoded
as zero disappear, and each coordinate has coefficient 4nᵢ − 1.
In particular no coefficient has absolute value less than one.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Pure
open Gadget Tests

variable {D q a : ℕ}

def err (g : Fin a → Option (Fin q)) (S : Mask q) : ℝ :=
  4 * (∑ t, (predict (g t) S : ℝ)) - ∑ i : Fin q, (mark (i ∉ S) : ℝ)

def weight (g : Fin a → Option (Fin q)) (i : Fin q) : ℝ :=
  4 * (∑ t, (mark (g t = some i) : ℝ)) - 1

theorem centered_err (g : Fin a → Option (Fin q)) (S : Mask q) :
    err g S - err g Sᶜ = Signs.total (weight g) univ S := by
  have one (x : Option (Fin q)) :
      (predict x S : ℝ) - predict x Sᶜ =
        ∑ i, (mark (x = some i) : ℝ) * Signs.eps S i := by
    cases x with
    | none => simp [predict]
    | some k =>
      rw [sum_eq_single_of_mem k (mem_univ _)]
      · by_cases h : k ∈ S <;> norm_num [predict,h,Signs.eps]
      · intro j _ hj
        simp [Ne.symm hj]
  have two (i : Fin q) : (mark (i ∉ S) : ℝ) - mark (i ∉ Sᶜ) = Signs.eps S i := by
    by_cases h : i ∈ S <;> norm_num [h,Signs.eps]
  calc
    _ = 4 * (∑ t, ((predict (g t) S : ℝ) - predict (g t) Sᶜ)) -
        ∑ i : Fin q, ((mark (i ∉ S) : ℝ) - mark (i ∉ Sᶜ)) := by
      rw [sum_sub_distrib,sum_sub_distrib,err,err]; ring
    _ = _ := by
      simp_rw [one,two]
      rw [sum_comm,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_mul,weight]; ring

theorem lower_mask (hq : q = 4 * D) (g : Fin a → Option (Fin q)) :
    4 * Real.sqrt D * Fintype.card (Mask q) ≤ 7 * ∑ S, |err g S| := by
  let flip : Equiv.Perm (Mask q) := ⟨fun S => Sᶜ,fun S => Sᶜ,compl_compl,compl_compl⟩
  have upper : (∑ S, |Signs.total (weight g) univ S|) ≤ 2 * ∑ S, |err g S| := by
    have h (S : Mask q) : |Signs.total (weight g) univ S| ≤ |err g S| + |err g (flip S)| := by
      rw [← centered_err]
      exact abs_sub _ _
    apply (sum_le_sum (s := univ) fun S _ => h S).trans
    rw [sum_add_distrib,Equiv.sum_comp flip (fun S => |err g S|),two_mul]
  have hc (i : Fin q) : 1 ≤ (weight g i) ^ 2 := by
    rw [weight, ← Nat.cast_sum]
    rcases Nat.eq_zero_or_pos (∑ t, mark (g t = some i)) with h | h
    · norm_num [h]
    · have he : (1 : ℝ) ≤ ↑(∑ t, mark (g t = some i)) :=
        by exact_mod_cast (show 1 ≤ ∑ t, mark (g t = some i) from h)
      nlinarith
  have hv := sum_le_sum (s := univ) fun i _ => hc i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hv
  have hd : (q : ℝ) = 4 * (D : ℝ) := by exact_mod_cast hq
  have hs : 2 * Real.sqrt D ≤ Real.sqrt (∑ i, weight g i ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith
  have hl := (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (Fintype.card (Mask q)))).trans
    (Signs.deviation (weight g))
  have hx : Real.sqrt 3 ≤ 7 / 4 := by
    apply Real.sqrt_le_iff.mpr; norm_num
  have hh := hl.trans (mul_le_mul hx upper (by positivity) (by norm_num))
  linarith only [hh]

theorem lower_word (hq : q = 4 * D) (g : Fin a → Option (Fin q)) :
    4 * Real.sqrt D * (4 : ℝ) ^ q ≤ 7 * ∑ w : Word q, |err g (A w)| := by
  have he := Equiv.sum_comp (wordEquiv q) (fun p => |err g p.1|)
  rw [Fintype.sum_prod_type] at he
  change (∑ w : Word q, |err g (A w)|) = ∑ S : Mask q, ∑ _T : Mask q, |err g S| at he
  rw [he]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,mask_card,Nat.cast_pow,Nat.cast_ofNat]
  have hb := lower_mask hq g
  rw [mask_card,Nat.cast_pow,Nat.cast_ofNat] at hb
  have h := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2 ^ q by positivity)
  rw [show (4 : ℝ) ^ q = 2 ^ q * 2 ^ q by rw [← mul_pow]; norm_num]
  linarith only [h]

theorem local_cost (c : Work D q → Fin a) (g : Fin a → Option (Fin q)) (w : Word q)
    (hc : ∀ t, valid (bit c t)) :
    |err g (A w)| ≤
      4 * (∑ t, (mark (bit c t (observe w) ≠ predict (g t) (A w)) : ℝ)) +
        waste D (observe w) := by
  have h (t : Fin a) :
      |(predict (g t) (A w) : ℝ) - bit c t (observe w)| ≤
        (mark (bit c t (observe w) ≠ predict (g t) (A w)) : ℝ) := by
    by_cases he : bit c t (observe w) = predict (g t) (A w)
    · simp [he]
    rw [mark_of he,Nat.cast_one,abs_le]
    have h₁ : (bit c t (observe w) : ℝ) ≤ 1 := by exact_mod_cast observed_le _ (hc t) w
    have h₂ : (predict (g t) (A w) : ℝ) ≤ 1 := by exact_mod_cast (mark_le _ :
      predict (g t) (A w) ≤ 1)
    have h₃ := Nat.cast_nonneg (α := ℝ) (bit c t (observe w))
    have h₄ := Nat.cast_nonneg (α := ℝ) (predict (g t) (A w))
    constructor <;> linarith
  have ht := (abs_sum_le_sum_abs (fun t => (predict (g t) (A w) : ℝ) -
    bit c t (observe w)) univ).trans (sum_le_sum fun t _ => h t)
  have hbit : (∑ t, (bit c t (observe w) : ℝ)) = copies D (observe w) := by
    rw [← Nat.cast_sum,total_bit]
  have hobs : (∑ i : Fin q, (mark (i ∉ A w) : ℝ)) = (selected (observe w)).card := by
    rw [← Nat.cast_sum,observed_size]
  rw [sum_sub_distrib,hbit,abs_le] at ht
  rw [err,hobs,waste,Nat.cast_sub (available _ _),Nat.cast_mul,
    Nat.cast_ofNat,abs_le]
  have hl : 4 * (copies D (observe w) : ℝ) ≤ (selected (observe w)).card :=
    by exact_mod_cast available D (observe w)
  constructor <;> linarith [ht.1,ht.2]

theorem upper_word (hD : 64 ≤ D) (hq : q = 4 * D) (c : Work D q → Fin a)
    (hc : ∀ t, valid (bit c t)) :
    4 * Real.sqrt D * (4 : ℝ) ^ q ≤
      7 * (4 * (216 * (∑ t, (holes (bit c t) : ℝ))) + 11 * (4 : ℝ) ^ q) := by
  choose g hg using fun t => decoder (bit c t) (hc t)
  have ht := sum_le_sum (s := univ) fun t _ => hg t
  rw [← mul_sum] at ht
  have hw : (∑ w : Word q, waste D (observe w)) ≤ 11 * 4 ^ q :=
    loss_one hD hq (.inl 6) 0 false
  apply (lower_word hq g).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (sum_le_sum (s := univ) fun w _ => local_cost c g w hc).trans
  rw [sum_add_distrib,← mul_sum,sum_comm]
  exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_left 4 ht) hw

theorem gap (hq : q = 4 * D) (hc : HasProperEdgeColoring (system D q) a) :
    (D : ℝ) + Real.sqrt (D : ℝ) / 2283120 - 5 ≤ (a : ℝ) := by
  have had := color_max (parameters hq).1 hc
  have he : (D : ℝ) ≤ a := by exact_mod_cast had
  by_cases hD : 64 ≤ D
  · obtain ⟨c,hc⟩ := hc
    have hv : ∀ t, valid (bit c t) := admissible hc
    have hh := (holes_budget hq hv).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 3 (loss_all hD hq)) _)
    have hb :
        4 * (∑ t, (holes (bit c t) : ℝ)) + (1255 * (4 : ℝ) ^ q) * (4 * (D : ℝ)) ≤
          (1255 * (4 : ℝ) ^ q) * (4 * (a : ℝ)) + 3 * (9350 * (4 : ℝ) ^ q) := by
      exact_mod_cast hh
    have hu := upper_word hD hq c hv
    have hp : (0 : ℝ) < 4 ^ q := by positivity
    have hl := mul_le_mul_of_nonneg_right he hp.le
    apply le_of_mul_le_mul_right _ hp
    linarith only [hb,hu,hl,hp]
  · have hs : Real.sqrt (D : ℝ) ≤ 8 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by norm_num,by exact_mod_cast (show D ≤ 8 ^ 2 by omega)⟩
    linarith

theorem existence : SpecGate.kahn_pure_large_multiplicities := by
  intro D _hD
  let q := 4 * D
  have hu : IsUniform (system D q) 3 := fun e => node_size e.1
  obtain ⟨hd,hf⟩ := parameters (show q = 4 * D from rfl)
  exact ⟨KahnVert q,Work D q,inferInstance,inferInstance,inferInstance,inferInstance,
    system D q,hu,hd,hf,heavy,incidence D,support_conflicts hu (incidence D),
    fun _ h => gap rfl h,fun _ h => gap rfl (list_to_proper h)⟩

end KahnDisproof.Pure
