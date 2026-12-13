module

public import KahnDisproof.Replication

@[expose] public section

/-!
Regular integer arrays. Hall's inequality counts mass over a set of
columns and over its entire neighborhood. Subtracting a permutation
matrix reduces both margins by one.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Factor

variable {I : Type} [Fintype I] [DecidableEq I]

def Regular (A : I → I → ℕ) (D : ℕ) : Prop :=
  (∀ i, ∑ j, A i j = D) ∧ (∀ j, ∑ i, A i j = D)

theorem matching {A : I → I → ℕ} {D : ℕ} (h : Regular A D) (hd : 0 < D) :
    ∃ σ : Equiv.Perm I, ∀ i, 0 < A i (σ i) := by
  let N := fun i => univ.filter (fun j => 0 < A i j)
  have hall (T : Finset I) : T.card ≤ (T.biUnion N).card := by
    have row (i : I) (hi : i ∈ T) : ∑ j ∈ T.biUnion N, A i j = D := by
      apply Eq.trans _ (h.1 i)
      refine sum_subset (subset_univ _) fun j _ hj => ?_
      by_contra hn
      exact hj (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero hn⟩⟩)
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      _ = ∑ i ∈ T, ∑ j ∈ T.biUnion N, A i j := by
        rw [sum_congr rfl row,sum_const,smul_eq_mul]
      _ ≤ ∑ j ∈ T.biUnion N, ∑ i, A i j := by
        rw [sum_comm]
        exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (subset_univ T)
          (fun _ _ _ => Nat.zero_le _)
      _ = _ := by simp only [h.2,sum_const,smul_eq_mul]
  obtain ⟨f,hf,hN⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩,
    fun i => (mem_filter.mp (hN i)).2⟩

theorem decompose (D : ℕ) (A : I → I → ℕ) (h : Regular A D) :
    ∃ σ : Fin D → Equiv.Perm I, ∀ i j, ∑ k, mark (σ k i = j) = A i j := by
  induction D generalizing A with
  | zero =>
    refine ⟨Fin.elim0, fun i j => ?_⟩
    rw [sum_zero_at (h.1 i) j]; simp
  | succ D ih =>
    obtain ⟨e,he⟩ := matching h (Nat.succ_pos _)
    let B := fun i j => A i j - mark (e i = j)
    have eq (i j : I) : B i j + mark (e i = j) = A i j := by
      apply Nat.sub_add_cancel
      by_cases hij : e i = j
      · subst j; rw [mark_of rfl]; exact he i
      · rw [mark_not hij]; exact Nat.zero_le _
    have reg : Regular B D := by
      constructor
      · intro i
        have ht := sum_congr (rfl : (univ : Finset I) = univ) fun j _ => eq i j
        rw [sum_add_distrib,sum_mark_eq,h.1] at ht
        omega
      · intro j
        have ht := sum_congr (rfl : (univ : Finset I) = univ) fun i _ => eq i j
        rw [sum_add_distrib,Equiv.sum_comp e (fun i => mark (i = j)),mark_eq_sum,h.2] at ht
        omega
    obtain ⟨σ,hσ⟩ := ih B reg
    refine ⟨Fin.cons e σ,fun i j => ?_⟩
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hσ]
    exact (add_comm _ _).trans (eq i j)

end KahnDisproof.Factor

namespace KahnDisproof.Replacement

variable {r D u m : ℕ}

theorem width (hu : 0 < u) (hd : u ≤ D) :
    let r := (D + u - 1) / u
    0 < r ∧ D ≤ r * u ∧ r * u ≤ D + u - 1 ∧ r ≤ D := by
  intro r
  have hr : r * u ≤ D + u - 1 := Nat.div_mul_le_self _ _
  have hh : D + u - 1 < (r + 1) * u :=
    (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self _)
  rw [add_mul,one_mul] at hh
  refine ⟨Nat.div_pos (by omega) hu,by omega,hr,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hu
    have hD1 : 1 ≤ D := by omega
    have hdu : (D - 1) * 1 ≤ (D - 1) * u := Nat.mul_le_mul_left _ hu
    have h2 : (D - 1) * u + u = D * u := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hD1]
    rw [mul_one] at hdu
    omega

def group (m u : ℕ) (i : Fin r) : ℕ :=
  min m ((i.val + 1) * u) - min m (i.val * u)

theorem group_le (m u : ℕ) (i : Fin r) : group m u i ≤ u := by
  rw [group,add_mul,one_mul]; omega

theorem group_sum (h : m ≤ r * u) : ∑ i : Fin r, group m u i = m := by
  let f := fun k : ℕ => min m (k * u)
  have hf : Monotone f := fun _ _ h => min_le_min le_rfl (Nat.mul_le_mul_right u h)
  change (∑ i : Fin r, (f (i.val + 1) - f i.val)) = m
  have hcongr : ∀ i ∈ Finset.range r,
      (if h : i < r then f ((⟨i, h⟩ : Fin r).val + 1) - f (⟨i, h⟩ : Fin r).val else 0) =
        f (i + 1) - f i := by
    intro i hi
    have hlt : i < r := mem_range.mp hi
    simp [hlt]
  rw [Finset.sum_fin_eq_sum_range, Finset.sum_congr rfl hcongr, sum_range_tsub hf]
  simp [f,h]

variable [NeZero r]

theorem first (h : u ≤ D) : group D u (0 : Fin r) = u := by
  simp [group,h]

/-- Columns are the first argument. The extra column and row are indexed by none. -/
def matrix (D u m : ℕ) : Option (Fin r) → Option (Fin r) → ℕ
  | none, none => D - m
  | none, some j => group m u j
  | some i, none => group m u i
  | some i, some j => group D u (i - j) - if i = j then group m u i else 0

omit [NeZero r] in
theorem cell_bound (D u m : ℕ) (i : Fin r) (j : Option (Fin r)) :
    matrix D u m (some i) j ≤ u := by
  cases j with
  | none => exact group_le _ _ _
  | some j => exact (Nat.sub_le _ _).trans (group_le _ _ _)

theorem regular (hu : u ≤ D) (hm : m ≤ D) (hr : D ≤ r * u) :
    Factor.Regular (matrix D u m (r := r)) D := by
  have hd (i j : Fin r) : matrix D u m (some i) (some j) +
      (if i = j then group m u i else 0) = group D u (i - j) := by
    apply Nat.sub_add_cancel
    split
    · subst j; rw [sub_self,first hu]; exact group_le _ _ _
    · exact Nat.zero_le _
  have base : D - m + (∑ i : Fin r, group m u i) = D := by
    rw [group_sum (hm.trans hr),Nat.sub_add_cancel hm]
  constructor
  · intro x
    rw [Fintype.sum_option]
    cases x with
    | none => exact base
    | some i =>
      have h := sum_congr (rfl : (univ : Finset (Fin r)) = univ) fun j _ => hd i j
      have he : ∑ j : Fin r, group D u (i - j) = D :=
        (Equiv.sum_comp (Equiv.subLeft i) (group D u)).trans (group_sum hr)
      rw [sum_add_distrib,he] at h
      simpa only [matrix,sum_ite_eq,mem_univ,ite_true,add_comm] using h
  · intro y
    rw [Fintype.sum_option]
    cases y with
    | none => exact base
    | some j =>
      have h := sum_congr (rfl : (univ : Finset (Fin r)) = univ) fun i _ => hd i j
      have he : ∑ i : Fin r, group D u (i - j) = D :=
        (Equiv.sum_comp (Equiv.subRight j) (group D u)).trans (group_sum hr)
      rw [sum_add_distrib,he] at h
      simpa only [matrix,sum_ite_eq',mem_univ,ite_true,add_comm] using h

end KahnDisproof.Replacement
