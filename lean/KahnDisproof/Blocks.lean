module

public import KahnDisproof.Replication

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof

variable {V B : Type} [DecidableEq V]

abbrev LabelsOf {B : Type} (w : B → ℕ) := Σ i, Fin (w i)

def blocks (S : B → Finset V) (w : B → ℕ) : MultiHypergraph V (LabelsOf w) :=
  ⟨fun e => S e.1⟩

variable [Fintype B]

theorem block_degree (S : B → Finset V) (w : B → ℕ) (v : V) :
    vertexDeg (blocks S w) v = ∑ i, mark (v ∈ S i) * w i := by
  rw [vertex_sum,Fintype.sum_sigma]
  simp only [blocks,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]

variable [DecidableEq B]

theorem fiber_count (w : B → ℕ) (i : B) :
    (univ.filter (fun e : LabelsOf w => e.1 = i)).card = w i := by
  rw [← mark_sum,Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ hj; simp [hj]

theorem block_mult {S : B → Finset V} (hi : Function.Injective S)
    (w : B → ℕ) (e : LabelsOf w) :
    supportMultiplicity (blocks S w) e = w e.1 := by
  simpa only [supportMultiplicity,blocks,hi.eq_iff] using fiber_count w e.1

theorem block_colors {S : B → Finset V} (hu : ∀ i, (S i).card = 3)
    (w : B → ℕ) (b a : ℕ) :
    HasProperEdgeColoring (replicateEdges (blocks S w) b) a ↔ Palettes S w b a :=
  palette_iff (fun e => hu e.1) _ _ Sigma.fst (fun _ => rfl) (fiber_count w)

omit [DecidableEq B] in
theorem mark_fiber {X : Type} (s : Finset X) (p : X → Prop) [DecidablePred p] :
    ∑ i : ↥s, mark (p i.val) = (s.filter p).card := by
  rw [sum_coe_sort s (fun x => mark (p x)),mark_sum]

theorem greedy_degree {H : MultiHypergraph V B} {k : ℕ}
    (hu : IsUniform H 3) (hd : ∀ v, vertexDeg H v ≤ k) :
    HasProperEdgeColoring H (3 * k) := by
  by_cases hb : Nonempty B
  · obtain ⟨x⟩ := hb
    obtain ⟨v,hv⟩ := triple_nonempty hu x
    have hp : 1 ≤ k := by
      have hh := hd v
      rw [vertex_sum] at hh
      exact (mark_of hv).ge.trans ((one_term (fun e => mark (v ∈ H.support e)) x).trans hh)
    have bound (e : B) : (conflicts H e).card ≤ 3 * (k - 1) := by
      let T := fun z => (univ.filter (fun f => z ∈ H.support f)).erase e
      have size (z) (hz : z ∈ H.support e) : (T z).card ≤ k - 1 := by
        have hm : e ∈ univ.filter (fun f => z ∈ H.support f) := mem_filter.mpr ⟨mem_univ _,hz⟩
        unfold T
        rw [card_erase_of_mem hm,← mark_sum,← vertex_sum]
        exact Nat.sub_le_sub_right (hd z) _
      apply le_trans _ ((card_biUnion_le (s := H.support e) (t := T)).trans
        ((sum_le_sum size).trans (by rw [sum_const,smul_eq_mul,hu])))
      apply card_le_card
      intro f hf
      obtain ⟨hn,hi⟩ := (mem_filter.mp hf).2
      obtain ⟨z,hz,hf'⟩ := not_disjoint_iff.mp hi
      exact mem_biUnion.mpr ⟨z,hz,mem_erase.mpr ⟨hn,mem_filter.mpr ⟨mem_univ _,hf'⟩⟩⟩
    have hlt : ∀ e, (conflicts H e).card ≤ 3 * k - 1 := fun e => (bound e).trans (by omega)
    have h := list_to_proper (greedy_list hlt)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ 3 * k)] at h
  · exact ⟨fun e => (hb ⟨e⟩).elim,fun e => (hb ⟨e⟩).elim⟩

/-- Partial palettes can be completed on the residual blocks with a
disjoint palette. Empty residual blocks cost no colors. -/
theorem finish_palette {S : B → Finset V} (hu : ∀ i, (S i).card = 3)
    {w : B → ℕ} {a b k : ℕ} (C : B → Finset (Fin a)) (hc : Compatible S C)
    (hd : ∀ v, (∑ i, mark (v ∈ S i) * (b * w i - (C i).card)) ≤ k) :
    Palettes S w b (a + 3 * k) := by
  let d := fun i => b * w i - (C i).card
  have hdeg (v : V) : vertexDeg (blocks S d) v ≤ k := by rw [block_degree]; exact hd v
  have hp := greedy_degree (H := blocks S d) (fun e => hu e.1) hdeg
  obtain ⟨A,hA,hp'⟩ := (block_colors hu d 1 (3 * k)).mp (rep_one.mpr hp)
  let f : Fin a ↪ Fin (a + 3 * k) := (Function.Embedding.inl.trans
    (finSumFinEquiv (m := a) (n := 3 * k)).toEmbedding)
  let g : Fin (3 * k) ↪ Fin (a + 3 * k) := (Function.Embedding.inr.trans
    (finSumFinEquiv (m := a) (n := 3 * k)).toEmbedding)
  have sep (i j) : Disjoint ((C i).map f) ((A j).map g) := by
    refine disjoint_left.mpr fun {c} h₁ h₂ => ?_
    obtain ⟨x,_,rfl⟩ := mem_map.mp h₁
    obtain ⟨y,_,he⟩ := mem_map.mp h₂
    have h := finSumFinEquiv.injective
      (show finSumFinEquiv (Sum.inr y) = finSumFinEquiv (Sum.inl x) from he)
    cases h
  let U := fun i => (C i).map f ∪ (A i).map g
  have enough (i : B) : b * w i ≤ (U i).card := by
    rw [show (U i).card = _ from card_union_of_disjoint (sep i i),card_map,card_map,
      hA,one_mul]; unfold d; omega
  choose F hF hsize using fun i => exists_subset_card_eq (enough i)
  refine ⟨F,hsize,fun i j hn v hi hj => Disjoint.mono (hF i) (hF j) ?_⟩
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨(disjoint_map f).mpr (hc i j hn v hi hj),sep i j⟩,
     disjoint_union_right.mpr ⟨(sep j i).symm,(disjoint_map g).mpr (hp' i j hn v hi hj)⟩⟩

end KahnDisproof
