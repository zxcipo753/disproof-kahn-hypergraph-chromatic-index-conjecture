module

public import KahnDisproof.Basic

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof
variable {V E : Type} [DecidableEq V] {H : MultiHypergraph V E} {a D : ℕ}

theorem color_degree [Fintype E] (hc : HasProperEdgeColoring H a) (v : V) :
    vertexDeg H v ≤ a := by
  obtain ⟨c,hc⟩ := hc
  let T := univ.filter (fun e => v ∈ H.support e)
  have hi : Set.InjOn c T := by
    intro e he f hf h
    by_contra hn
    exact disjoint_left.mp (hc e f hn h) (mem_filter.mp he).2 (mem_filter.mp hf).2
  rw [vertex_sum, mark_sum, ← card_image_of_injOn hi]
  simpa using card_le_univ (T.image c)

theorem color_max [Fintype E] (hd : HasMaxDegree H D) (hc : HasProperEdgeColoring H a) :
    D ≤ a := by
  obtain ⟨v,hv⟩ := hd.2
  exact hv.symm.le.trans (color_degree hc v)

theorem support_conflicts [Fintype E] (hu : IsUniform H 3)
    (hs : ∀ v, ((univ.image H.support).filter (fun S => v ∈ S)).card ≤ 4) (e : E) :
    ((univ.image H.support).filter
      (fun S => S ≠ H.support e ∧ ¬ Disjoint S (H.support e))).card ≤ 9 := by
  let T := fun v => ((univ.image H.support).filter (fun S => v ∈ S)).erase (H.support e)
  have size (v : V) (hv : v ∈ H.support e) : (T v).card ≤ 3 := by
    have hm : H.support e ∈ (univ.image H.support).filter (fun S => v ∈ S) :=
      mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hv⟩
    unfold T
    rw [card_erase_of_mem hm]
    have := hs v
    omega
  apply le_trans _ ((card_biUnion_le (s := H.support e) (t := T)).trans
    ((sum_le_sum size).trans (by rw [sum_const, smul_eq_mul, hu])))
  apply card_le_card
  intro S h
  obtain ⟨hi,hn,hd⟩ := mem_filter.mp h
  obtain ⟨v,hv,he⟩ := not_disjoint_iff.mp hd
  exact mem_biUnion.mpr ⟨v,he,mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hi,hv⟩⟩⟩

variable [Fintype E] [DecidableEq E]

theorem quarter_cover {I : Type*} [Fintype I] (p : I → E → Prop)
    (hm : ∀ i v, (∑ e, mark (v ∈ H.support e ∧ p i e)) ≤ 1)
    (hc : ∀ e, ∑ i, mark (p i e) = 4) (hi : Fintype.card I = 4 * D) :
    HasFractionalEdgeColoring H D := by
  classical
  let R := fun i => univ.filter (p i)
  let w := fun M : Finset E => ∑ i, if R i = M then (1 / 4 : ℝ) else 0
  let B := univ.image R
  have row (i : I) (T : Finset (Finset E)) :
      (∑ M ∈ T, if R i = M then (1 / 4 : ℝ) else 0) =
      if R i ∈ T then 1 / 4 else 0 := by simp
  refine ⟨B, w, ?_, ?_, ?_⟩
  · intro M hM
    obtain ⟨i, _, rfl⟩ := mem_image.mp hM
    refine ⟨?_, sum_nonneg fun _ _ => by split <;> norm_num⟩
    intro e he f hf hn
    exact (assignment_bound H (p i)).mp (hm i) e f hn
      (mem_filter.mp he).2 (mem_filter.mp hf).2
  · intro e
    unfold w
    rw [sum_comm]
    have hb (i : I) : R i ∈ B := mem_image_of_mem _ (mem_univ i)
    simp only [row, mem_filter, hb, true_and]
    have he (i : I) : (if e ∈ R i then (1 / 4 : ℝ) else 0) =
        (mark (p i e) : ℝ) * (1 / 4) := by
      by_cases h : p i e <;> simp [R, h]
    simp_rw [he]
    rw [← sum_mul, ← Nat.cast_sum, hc]
    norm_num
  · unfold w
    rw [sum_comm]
    have hb (i : I) : R i ∈ B := mem_image_of_mem _ (mem_univ i)
    simp only [row, hb, ite_true, sum_const, card_univ, nsmul_eq_mul, hi]
    push_cast
    linarith

end KahnDisproof
