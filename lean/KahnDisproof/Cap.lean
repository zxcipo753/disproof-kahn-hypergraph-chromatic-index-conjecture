module

public import KahnDisproof.Scaling

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Digit

theorem realized {V E : Type} [DecidableEq V] [Fintype E] {H : MultiHypergraph V E}
    {u : ℕ} (hu : 1 ≤ u) (h : IsUniform H 3) (hc : HasCodegree H 3 u) :
    ∃ e, u ≤ supportMultiplicity H e := by
  obtain ⟨S,hs,he⟩ := hc.2
  unfold degOn at he
  obtain ⟨e,he'⟩ := card_pos.mp (lt_of_lt_of_eq (show 0 < u from hu) he.symm)
  have eq (f) (hf : f ∈ univ.filter (fun i => S ⊆ H.support i)) : S = H.support f :=
    eq_of_subset_of_card_le (mem_filter.mp hf).2 ((h f).trans hs.symm).le
  refine ⟨e,he.ge.trans (card_le_card fun f hf => mem_filter.mpr ⟨mem_univ _,?_⟩)⟩
  exact (eq f hf).symm.trans (eq e he')

theorem shorter : SpecGate.kahn_shorter_addresses_vertex_bound := by
  refine ⟨200000,rfl,?_⟩
  intro d D u hd hD hu huD
  let nd : NeZero d := ⟨by omega⟩
  have hD₁ : 1 ≤ D := by omega
  obtain ⟨q,hq,hqD,h,hw,hp⟩ := weights hD
  obtain ⟨a⟩ := addresses hd q
  obtain ⟨W,F,fw,dw,ff,df,J,hj,hj',tp,dc,lin,hcap,eq,colors,size⟩ :=
    Replacement.transfer hD₁ hu huD (uniform a h) (maximum a h hw) (cover a h hw)
      (M := marked a h) inter_subset_right (marked_star a h) (light_trip a h) (light_linear a h)
  let R := Transversal.graph J D
  have unif : IsUniform R 3 := Transversal.uniform J hj
  have reg : ∀ v, vertexDeg R v = D := Transversal.degree J hj'
  have linear : LinearSupports R := Transversal.linear J lin
  obtain ⟨e,he⟩ := realized hu hj (eq (full_support a h hD₁ hw)).2
  have wit : ∃ f, u ≤ supportMultiplicity R f :=
    ⟨.inl (0,e),he.trans_eq (Transversal.copy_fiber hj (0 : Transversal.Layer D) e).symm⟩
  have code := disjoint_codegrees unif linear (Transversal.cap hj hcap hu) wit
  have doub : DoubleCover R D := (double_iff unif).mpr
    (Transversal.extend_color hj' ((double_iff hj).mp dc))
  obtain ⟨w,_⟩ := hj'.2
  have high : HasMaxDegree R D := ⟨fun v => (reg v).le,(0,w),reg _⟩
  have single : HasProperEdgeColoring R (D + D / 3) :=
    rep_one.mp (Transversal.extend_color hj'
      ((colors 1 le_rfl _).1 (rep_one.mpr (color a h hw hp))))
  refine ⟨Transversal.Layer D × W,Transversal.Job J D,inferInstance,inferInstance,
    inferInstance,inferInstance,R,⟨unif,reg,Transversal.trip J tp,code.1,code.2,linear,
      cover_perfect doub reg,?_⟩,?_⟩
  · intro b hb
    refine ⟨rep_exact doub high b,even_colors unif doub,fun ho => ?_⟩
    have lower (k : ℕ) (hc : HasProperEdgeColoring (replicateEdges R b) k) :
        400000000 * d * 4 ^ (d-1) * (b * D) + u ≤ 400000000 * d * 4 ^ (d-1) * k := by
      have hJ := Transversal.restrict_color hc
      exact cost hd hD hu huD (Replacement.width hu huD).2.2.1 (rep_min hj' hJ)
        (count_bound hw hp hq ho ((colors b hb k).2 hJ))
    exact ⟨odd_colors unif doub single ho,lower,fun k hl => lower k (list_to_proper hl)⟩
  · apply (Transversal.order (V := W) hD₁).trans
    refine le_trans ?_ ((order a hd hD hqD).trans ?_)
    · exact Nat.mul_le_mul_left _ (size.trans (Nat.add_le_add le_rfl
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (marked_size a h)))))
    · unfold count
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left d (radix_mono hqD)))

theorem cap : SpecGate.kahn_prescribed_codegrees_replication := by
  intro D u hD hu huD
  obtain ⟨_,_,h⟩ := shorter
  obtain ⟨V,E,fv,dv,fe,de,R,hr,_⟩ := h 1 D u le_rfl hD hu huD
  exact ⟨V,E,fv,dv,fe,de,R,hr⟩

end KahnDisproof.Digit
