module

public import KahnDisproof.FiniteDraw

@[expose] public section

/-!
Sample one independent set for each color in the finite palette.
The exponential tilt η/2 works uniformly over the blocks and avoids
the need to divide by an individual block's expected count.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Sampling

theorem exponent {η m b k p : ℝ} (hη : 0 < η) (h₁ : η ≤ 1)
    (hm : 0 ≤ m) (hb : b ≤ m) (hk : (1 + η) * m ≤ k * p) :
    η / 2 * m + k * (p * (Real.exp (-(η / 2)) - 1)) ≤ -η ^ 2 * b / 4 := by
  have hq := Draw.quadratic (show 0 ≤ η / 2 by positivity)
  have hn : Real.exp (-(η / 2)) - 1 ≤ 0 := by nlinarith
  have hl := mul_le_mul_of_nonneg_right hk (neg_nonneg.mpr hn)
  have he := mul_le_mul_of_nonneg_left hq (show 0 ≤ (1 + η) * m by positivity)
  have ht := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ η ^ 2 * m by positivity)
  have hd := mul_le_mul_of_nonneg_left hb (sq_nonneg η)
  linarith only [hl, he, ht, hd]

variable {I V : Type} [Fintype I]

theorem bernoulli (p : I → ℝ) (hs : ∑ i, p i = 1) (A : I → Prop) (t : ℝ) :
    (∑ i, p i * Real.exp (if A i then -t else 0)) ≤
      Real.exp ((∑ i ∈ univ.filter A, p i) * (Real.exp (-t) - 1)) := by
  apply le_trans _ (Real.add_one_le_exp _)
  rw [sum_filter, sum_mul]
  conv_rhs => rhs; rw [← hs]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => le_of_eq ?_
  by_cases h : A i
  · rw [ite_eq_left h, ite_eq_left h]; ring
  · simp [h]

theorem draw (P : Finset ℕ) (T : Finset (V × Finset ℕ))
    (A : V → I → Prop) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (m : V → ℕ) (m₀ : ℕ) (hm : ∀ v, m₀ ≤ m v)
    (η : ℝ) (hη : 0 < η) (h₁ : η ≤ 1)
    (ht : ∀ t ∈ T, t.2 ⊆ P ∧
      (1 + η) * m t.1 ≤ (t.2.card : ℝ) * ∑ i ∈ univ.filter (A t.1), p i)
    (hj : (T.card : ℝ) * Real.exp (-(η ^ 2) * m₀ / 4) < 1) :
    ∃ f : P → I, ∀ t ∈ T, m t.1 ≤
      (univ.filter (fun c : P => c.val ∈ t.2 ∧ A t.1 (f c))).card := by
  let base := fun t : V × Finset ℕ => η / 2 * m t.1
  let inc := fun (t : V × Finset ℕ) (c : P) i =>
    if c.val ∈ t.2 ∧ A t.1 i then -(η / 2) else (0 : ℝ)
  have bound (t : V × Finset ℕ) (h : t ∈ T) :
      Real.exp (base t) * (∏ c, ∑ i, p i * Real.exp (inc t c i)) ≤
        Real.exp (-(η ^ 2) * m₀ / 4) := by
    let μ := ∑ i ∈ univ.filter (A t.1), p i
    let u := μ * (Real.exp (-(η / 2)) - 1)
    let W := fun c : ℕ => if c ∈ t.2 then Real.exp u else 1
    have one (c : P) : (∑ i, p i * Real.exp (inc t c i)) ≤ W c := by
      by_cases hc : c.val ∈ t.2
      · simp only [inc, hc, true_and, W, ite_true]
        exact bernoulli p hs (A t.1) (η / 2)
      · simp [W, inc, hc, hs]
    apply le_trans (mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ => sum_nonneg fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le)
        (fun c _ => one c)) (Real.exp_pos _).le)
    have he : P.filter (· ∈ t.2) = t.2 := by
      ext c; simp only [mem_filter]; exact and_iff_right_of_imp fun hc => (ht t h).1 hc
    rw [prod_coe_sort P W]
    unfold W
    rw [← prod_filter, he, prod_const, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    exact exponent hη h₁ (by positivity : (0 : ℝ) ≤ m t.1)
      (by exact_mod_cast hm t.1) (ht t h).2
  obtain ⟨f,hf⟩ := Draw.simultaneous p hp hs T base inc _ bound hj
  refine ⟨f, fun t h => ?_⟩
  have hr := hf t h
  unfold base inc at hr
  rw [← sum_filter, sum_const, nsmul_eq_mul] at hr
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hn.le)
    (show (0 : ℝ) ≤ η / 2 by positivity)
  linarith

theorem demand [DecidableEq V] (G : SimpleGraph V) (m : V → ℕ)
    (S : I → Finset (Σ v, Fin (m v))) (w : I → ℝ)
    (hi : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → x.1 ≠ y.1 ∧ ¬ G.Adj x.1 y.1)
    (hc : ∀ x, (∑ i ∈ univ.filter (fun i => x ∈ S i), w i) = 1) (v : V) :
    (∑ i ∈ univ.filter (fun i => ∃ j, Sigma.mk v j ∈ S i), w i) = (m v : ℝ) := by
  have h (i : I) : (∑ j : Fin (m v), if Sigma.mk v j ∈ S i then w i else 0) =
      if ∃ j, Sigma.mk v j ∈ S i then w i else 0 := by
    by_cases he : ∃ j, Sigma.mk v j ∈ S i
    · rw [ite_eq_left he]
      obtain ⟨j,hj⟩ := he
      rw [sum_eq_single_of_mem j (mem_univ _), ite_eq_left hj]
      intro k _ hkj
      apply ite_eq_right
      intro hk
      exact (hi i _ hk _ hj (fun heq => hkj (eq_of_heq (Sigma.mk.inj heq).2))).1 rfl
    · rw [ite_eq_right he]
      exact sum_eq_zero fun j _ => ite_eq_right fun hj => he ⟨j,hj⟩
  rw [sum_filter]
  simp_rw [← h]
  rw [sum_comm]
  simp_rw [← sum_filter, hc]
  simp

set_option maxHeartbeats 800000 in
theorem coloring : SpecGate.kahn_list_sampling_upper_bound := by
  intro V fv dv nv G m m₀ h₀ hm I fi S w hw hi hc F hF η hη h₁ L₀ L hL
  let T := univ.image (fun x : Σ v, Fin (m v) => (x.1, L x))
  let P := univ.biUnion L
  let W := ∑ i, w i
  let A := fun (v : V) i => ∃ j, Sigma.mk v j ∈ S i
  have hd (v : V) : (∑ i ∈ univ.filter (A v), w i) = (m v : ℝ) :=
    demand G m S w hi hc v
  have hW : 0 < W := by
    obtain ⟨v⟩ := nv
    have hp : (0 : ℝ) < m v := by exact_mod_cast h₀.trans_le (hm v)
    rw [← hd] at hp
    exact hp.trans_le (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hw i))
  let p := fun i => w i / W
  have hp (i : I) : 0 ≤ p i := div_nonneg (hw i) hW.le
  have hs : ∑ i, p i = 1 := by unfold p; rw [← sum_div]; exact div_self hW.ne'
  have ht (t : V × Finset ℕ) (h : t ∈ T) :
      t.2 ⊆ P ∧ (1 + η) * m t.1 ≤ (t.2.card : ℝ) * ∑ i ∈ univ.filter (A t.1), p i := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    refine ⟨fun c hc' => mem_biUnion.mpr ⟨x,mem_univ _,hc'⟩, ?_⟩
    change (1 + η) * m x.1 ≤ ((L x).card : ℝ) * ∑ i ∈ univ.filter (A x.1), w i / W
    rw [← sum_div, hd, (hL x).2, ← mul_div_assoc, le_div_iff₀ hW, mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 1 + η)).trans (Nat.le_ceil _))
      (Nat.cast_nonneg _)
  intro _J hj
  have ht' : ∀ t ∈ T, t.2 ⊆ P ∧
      (1 + η) * m t.1 ≤ (t.2.card : ℝ) * ∑ i ∈ @Finset.filter I (A t.1) (fun _ => Classical.propDecidable _) univ, p i := by
    intro t h; convert ht t h
  obtain ⟨f,hf⟩ := draw P T A p hp hs m m₀ hm η hη h₁ ht' hj
  let avail := fun x : Σ v, Fin (m v) => univ.filter (fun c : P => c.val ∈ L x ∧ A x.1 (f c))
  have pick (v : V) : ∃ g : Fin (m v) → P, Function.Injective g ∧
      ∀ j, g j ∈ avail ⟨v,j⟩ := by
    apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun j => avail ⟨v,j⟩)).mp
    intro s
    rcases s.eq_empty_or_nonempty with he | ⟨j,hj'⟩
    · simp [he]
    have hb : m v ≤ (avail ⟨v,j⟩).card := by
      convert hf (v,L ⟨v,j⟩) (mem_image.mpr ⟨⟨v,j⟩,mem_univ _,rfl⟩)
    have hu : s.card ≤ m v := by simpa using card_le_univ s
    exact (hu.trans hb).trans (card_le_card fun _ h => mem_biUnion.mpr ⟨j,hj',h⟩)
  choose g hg ha using pick
  have hit (v : V) (j : Fin (m v)) : (g v j).val ∈ L ⟨v,j⟩ ∧ A v (f (g v j)) :=
    (mem_filter.mp (ha v j)).2
  refine ⟨fun x => (g x.1 x.2).val,
    fun x => ⟨(hit x.1 x.2).1,(hL x).1 (hit x.1 x.2).1⟩, ?_⟩
  rintro ⟨v,j⟩ ⟨u,k⟩ hne hrel he
  have heq : g v j = g u k := Subtype.ext he
  rcases hrel with hv | hadj
  · change v = u at hv
    subst u
    exact hne (congrArg (Sigma.mk v) (hg v heq))
  · change G.Adj v u at hadj
    obtain ⟨a,ha'⟩ := (hit v j).2
    obtain ⟨b,hb'⟩ := (hit u k).2
    rw [heq] at ha'
    exact (hi _ _ ha' _ hb' (fun he' => hadj.ne (congrArg Sigma.fst he'))).2 hadj

end KahnDisproof.Sampling
