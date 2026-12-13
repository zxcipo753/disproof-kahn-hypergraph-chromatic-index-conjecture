module

public import KahnDisproof.Ports

@[expose] public section

/-!
Count directed exits from the intact positive cycles. A permutation
balances the two directions across a cut, so each defective cycle
pays for at most sixteen exits. Each such cycle has at least two holes.
-/

noncomputable section
open Finset

namespace KahnDisproof.Ports

variable {P Z : Type}

theorem two_misses (b : Node P → ℕ) (p : P) (hs : sound b p) :
    2 * mark (errors b p ≠ 0) ≤ errors b p := by
  let a := fun t => b (p,t,true)
  let e : Equiv.Perm (Fin 17) := ⟨advance,prev,prev_next,next_prev⟩
  have h₁ := sum_congr (rfl : (univ : Finset (Fin 17)) = univ) fun t _ =>
    Nat.sub_add_cancel (hs t).1
  have h₂ := sum_congr (rfl : (univ : Finset (Fin 17)) = univ) fun t _ =>
    Nat.sub_add_cancel (hs t).2
  rw [sum_add_distrib, sum_add_distrib] at h₁ h₂
  have he : (∑ t, b (p,advance t,true)) = ∑ t, b (p,t,true) := Equiv.sum_comp e a
  rw [he] at h₂
  by_cases h : errors b p = 0
  · simp [h]
  · rw [mark_of h]
    unfold errors at h ⊢
    omega

variable [Fintype P] [DecidableEq P]

theorem cut_balance (π : Escape.Tuple P) (U : Finset P) :
    Escape.exits Uᶜ π = Escape.exits U π := by
  unfold Escape.exits
  refine sum_congr rfl fun s _ => ?_
  have measure (T : Finset P) :
      (T.filter (fun p => π s p ∉ T)).card =
        ∑ p, mark (p ∈ T ∧ π s p ∉ T) := by
    rw [mark_sum]; congr 1; ext; simp
  rw [measure, measure]
  have one (p : P) :
      mark (p ∈ Uᶜ ∧ π s p ∉ Uᶜ) + mark (p ∈ U) =
        mark (p ∈ U ∧ π s p ∉ U) + mark (π s p ∈ U) := by
    by_cases hp : p ∈ U <;> by_cases hq : π s p ∈ U <;> simp [hp,hq]
  have h := sum_congr (rfl : (univ : Finset P) = univ) fun p _ => one p
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp (π s) (fun p => mark (p ∈ U))] at h
  exact Nat.add_right_cancel h

theorem sharp_local (π : Escape.Tuple P)
    (hex : ∀ U : Finset P, 1 ≤ U.card → 2 * U.card ≤ Fintype.card P →
      U.card ≤ Escape.exits U π) (b : Node P → ℕ) (hs : ∀ p, sound b p)
    (hc : ∀ (s : Fin 16) p, ∃ t u, b (p,t,true) + b (π s p,u,false) ≤ 1) :
    ∃ z : Bool, ∀ sign : P → Bool,
      (∑ p, mark (b (p,0,sign p) ≠ mark (lit z (sign p) = true))) ≤
        9 * ∑ p, errors b p := by
  let U := univ.filter fun p => errors b p = 0 ∧ vote b p = true
  let d := fun p => mark (errors b p ≠ 0)
  have arc (s : Fin 16) : (U.filter (fun p => π s p ∉ U)).card ≤ ∑ p, d p := by
    rw [← Equiv.sum_comp (π s) d, ← mark_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun i _ _ => Nat.zero_le (d (π s i))))
    refine sum_le_sum fun p hp => ?_
    by_cases h : errors b (π s p) = 0
    · have hm : π s p ∈ U := by
        obtain ⟨t,u,hu⟩ := hc s p
        obtain ⟨he,hv⟩ := (mem_filter.mp hp).2
        rw [alternate b p (hs p) he t true, alternate b _ (hs _) h u false, hv] at hu
        refine mem_filter.mpr ⟨mem_univ _,h,?_⟩
        cases hv' : vote b (π s p) <;> simp [lit,hv'] at hu ⊢
      simp [hm]
    · unfold d
      rw [mark_of h]
      exact mark_le _
  have hcut : Escape.exits U π ≤ 16 * ∑ p, d p := by
    apply (sum_le_sum (s := univ) fun s _ => arc s).trans
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
  have side (T : Finset P) (ht : 2 * T.card ≤ Fintype.card P)
      (he : Escape.exits T π = Escape.exits U π) : T.card ≤ 16 * ∑ p, d p := by
    by_cases h : 1 ≤ T.card
    · exact (hex T h ht).trans (he.le.trans hcut)
    · omega
  obtain ⟨z,hz⟩ : ∃ z : Bool, (∑ p, mark (decide (p ∈ U) ≠ z)) ≤ 16 * ∑ p, d p := by
    by_cases h : 2 * U.card ≤ Fintype.card P
    · refine ⟨false, ?_⟩
      simpa only [ne_eq, decide_eq_false_iff_not, not_not, mark_mem_sum] using
        (show (∑ p, mark (p ∈ U)) ≤ 16 * ∑ p, d p by rw [mark_mem_sum]; exact side U h rfl)
    · refine ⟨true, ?_⟩
      have hs' := side Uᶜ (by rw [card_compl]; omega) (cut_balance π U)
      rw [← mark_mem_sum Uᶜ] at hs'
      simpa only [ne_eq, decide_eq_true_eq, mem_compl] using hs'
  refine ⟨z, fun sign => ?_⟩
  have hh := sum_le_sum (s := univ) fun p _ => two_misses b p (hs p)
  rw [← mul_sum] at hh
  change 2 * (∑ p, d p) ≤ _ at hh
  calc
    _ ≤ ∑ p, (mark (decide (p ∈ U) ≠ z) + d p) := by
      refine sum_le_sum fun p _ => ?_
      by_cases he : errors b p = 0
      · have hv : decide (p ∈ U) = vote b p := by simp [U,he]
        rw [alternate b p (hs p) he, hv]
        by_cases hm : vote b p = z
        · simp [hm]
        · rw [mark_of hm]; exact (mark_le _).trans (Nat.le_add_right _ _)
      · unfold d; rw [mark_of he]; exact (mark_le _).trans (Nat.le_add_left _ _)
    _ ≤ _ := by rw [sum_add_distrib]; omega

variable [DecidableEq Z]


theorem sharp_decode [Fintype Z] (g : P → Z) (b : Node P → ℕ)
    (hb : ∀ l, b (left l) + b (right (wire g) l) ≤ 1) (sign : P → Bool) :
    ∃ val : Z → Bool,
      (∑ p, mark (b (p,0,sign p) ≠ mark (lit (val (g p)) (sign p) = true))) ≤
        9 * ∑ l, gap g b l := by
  let err := fun p z => mark (b (p,0,sign p) ≠ mark (lit z (sign p) = true))
  have one (z : Z) : ∃ v, (∑ p : Fiber g z, err p.val v) ≤
      9 * ∑ p : Fiber g z, errors b p.val := by
    let c : Node (Fiber g z) → ℕ := fun n => b (n.1.val,n.2)
    have hs (p : Fiber g z) : sound c p := fun t =>
      ⟨hb (.inl (.inl (p.val,t))), hb (.inl (.inr (p.val,t)))⟩
    have hc (s : Fin 16) (p : Fiber g z) :
        ∃ t u, c (p,t,true) + c (localPerm g z s p,u,false) ≤ 1 := by
      have hh := hb (.inr (s,p.val))
      have hw : wire g s p.val = (localPerm g z s p).val :=
        lift_apply g (fun w => localPerm g w s) z p
      simp only [left, right, hw] at hh
      exact ⟨s.succ,s.succ,hh⟩
    obtain ⟨v,hv⟩ := sharp_local (localPerm g z) (Escape.exists_tuple _).choose_spec c hs hc
    exact ⟨v,hv (fun p => sign p.val)⟩
  choose val hv using one
  refine ⟨val, ?_⟩
  have ht := sum_le_sum (s := univ) fun z _ => hv z
  rw [← mul_sum, fiber_sum g (errors b)] at ht
  change (∑ p, err p (val (g p))) ≤ _
  rw [← fiber_sum g (fun p => err p (val (g p)))]
  have he : (∑ z, ∑ p : Fiber g z, err p.val (val (g p.val))) =
      ∑ z, ∑ p : Fiber g z, err p.val (val z) :=
    sum_congr rfl fun _ _ => sum_congr rfl fun p _ => by rw [p.property]
  rw [he]
  apply ht.trans
  apply Nat.mul_le_mul_left
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  apply le_trans _ (Nat.le_add_right _ _)
  simp only [Fintype.sum_prod_type, errors, sum_add_distrib, gap, left, right, le_refl]

end KahnDisproof.Ports
