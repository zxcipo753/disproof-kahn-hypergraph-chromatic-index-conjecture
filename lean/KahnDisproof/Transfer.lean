module

public import KahnDisproof.TransferColors

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Replacement

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {H : MultiHypergraph V E} {M : Finset (Finset V)} {D u s : ℕ}

abbrev Keep (H : MultiHypergraph V E) (M : Finset (Finset V)) :=
  {e : E // H.support e ∉ M}

def index (H : MultiHypergraph V E) (M : Finset (Finset V)) (e : E) :
    Keep H M ⊕ ↥M :=
  if he : H.support e ∈ M then .inr ⟨H.support e,he⟩ else .inl ⟨e,he⟩

def mass (H : MultiHypergraph V E) (x : ↥M) :=
  (univ.filter (fun e => H.support e = x.val)).card

omit [Fintype V] [DecidableEq E] in
theorem mass_le (hd : HasMaxDegree H D) (x : ↥M) (hx : x.val.card = 3) : mass H x ≤ D := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < x.val.card by omega)
  apply le_trans _ (hd.1 v)
  refine card_le_card fun e he => mem_filter.mpr ⟨mem_univ _,singleton_subset_iff.mpr ?_⟩
  rw [(mem_filter.mp he).2]; exact hv

omit [Fintype V] in
theorem index_size (H : MultiHypergraph V E) (M : Finset (Finset V))
    (i : Keep H M ⊕ ↥M) :
    (univ.filter (fun e => index H M e = i)).card =
      baseWeight (mass H (M := M)) i := by
  cases i with
  | inl y =>
    have he : univ.filter (fun e => index H M e = .inl y) = {y.val} := by
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      rw [index]
      split
      · rename_i h
        exact iff_of_false (by simp) (by rintro rfl; exact y.property h)
      · simp [Subtype.ext_iff]
    rw [he, card_singleton]
    rfl
  | inr x =>
    unfold baseWeight
    change _ = (univ.filter (fun e => H.support e = x.val)).card
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and]
    rw [index]
    split
    · simp [Subtype.ext_iff]
    · rename_i h
      exact iff_of_false (by simp) (fun he => h (he.symm ▸ x.property))

omit [DecidableEq V] in
theorem ground_size {X : Type} [Fintype X] {r : ℕ} (hr : r ≤ D) :
    Fintype.card (Ground V X r) ≤ Fintype.card V + 12 * Fintype.card X * D ^ 2 := by
  simp only [Ground,Entry,Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_option]
  have h₁ : r ≤ D ^ 2 := hr.trans (by nlinarith)
  have h₂ : r * r ≤ D ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hr hr
  have hx := Nat.mul_le_mul_left (Fintype.card X) h₁
  have hy := Nat.mul_le_mul_left (Fintype.card X) h₂
  linarith only [hx,hy]

omit [DecidableEq E] [Fintype V] in
theorem marked_enum (hu : IsUniform H 3) (hM : M ⊆ univ.image H.support) :
    ∃ p : ↥M → Fin 3 → V, (∀ x, Function.Injective (p x)) ∧
      (∀ x, univ.image (p x) = x.val) ∧ (∀ x : ↥M, x.val.card = 3) := by
  have h (x : ↥M) : x.val.card = 3 := by
    obtain ⟨e,_,he⟩ := mem_image.mp (hM x.property)
    rw [← he,hu]
  let f := fun x : ↥M => (Fintype.equivFinOfCardEq
    (show Fintype.card ↥(x.val) = 3 by rw [Fintype.card_coe,h])).symm
  refine ⟨fun x j => (f x j).val,fun x => Subtype.val_injective.comp (f x).injective,?_,h⟩
  intro x
  ext v
  constructor
  · intro hv; obtain ⟨j,_,rfl⟩ := mem_image.mp hv; exact (f x j).property
  · intro hv
    obtain ⟨j,hj⟩ := (f x).surjective ⟨v,hv⟩
    exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩

set_option maxHeartbeats 800000 in
theorem transfer (_hd : 1 ≤ D) (hu : 1 ≤ u) (huD : u ≤ D)
    (h₃ : IsUniform H 3) (hmax : HasMaxDegree H D) (hcov : DoubleCover H D)
    (hM : M ⊆ univ.image H.support)
    (hs : ∀ v, (M.filter (fun S => v ∈ S)).card ≤ s)
    (ht : ∃ π : V → Fin 3, ∀ e, H.support e ∉ M →
        ∀ j : Fin 3, ∃! v, v ∈ H.support e ∧ π v = j)
    (hl : ∀ e f, H.support e ∉ M → H.support f ∉ M → e ≠ f →
        (H.support e ∩ H.support f).card ≤ 1) :
    let r := (D + u - 1) / u
    ∃ (W F : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype F) (_ : DecidableEq F)
      (J : MultiHypergraph W F),
      IsUniform J 3 ∧ HasMaxDegree J D ∧ Tripartite J ∧ DoubleCover J D ∧
      LinearSupports J ∧ (∀ e, supportMultiplicity J e ≤ u) ∧
      ((∃ e, H.support e ∈ M ∧ supportMultiplicity H e = D) →
        HasCodegree J 2 u ∧ HasCodegree J 3 u) ∧
      (∀ b : ℕ, 1 ≤ b → ∀ a : ℕ,
        (HasProperEdgeColoring (replicateEdges H b) a →
          HasProperEdgeColoring (replicateEdges J b) a) ∧
        (HasProperEdgeColoring (replicateEdges J b) a →
          HasProperEdgeColoring (replicateEdges H b) (a + 9 * s * r * (a - b * D)))) ∧
      Fintype.card W ≤ Fintype.card V + 12 * M.card * D ^ 2 := by
  intro r
  obtain ⟨π,hπ⟩ := ht
  obtain ⟨hpos,hr,_,hle⟩ := width hu huD
  let nr : NeZero r := ⟨Nat.ne_of_gt hpos⟩
  obtain ⟨p,hp,hp',hcard⟩ := marked_enum h₃ hM
  let U := fun y : Keep H M => H.support y.val
  let m := fun x : ↥M => mass H x
  have hm (x : ↥M) : m x ≤ D := mass_le hmax x (hcard x)
  have hy (y : Keep H M) : (U y).card = 3 := h₃ y.val
  have lin (y z : Keep H M) (hne : y ≠ z) : (U y ∩ U z).card ≤ 1 :=
    hl _ _ y.property z.property (fun h => hne (Subtype.ext h))
  have colH (b a : ℕ) : HasProperEdgeColoring (replicateEdges H b) a ↔
      Palettes (base U p) (baseWeight m) b a := by
    apply palette_iff h₃ _ _ (index H M) _ (index_size H M)
    intro e
    unfold index
    split
    · rename_i he; exact (hp' ⟨H.support e,he⟩).symm
    · rfl
  let S := support U p (r := r)
  let wt := weight D u m (Y := Keep H M) (r := r)
  let J := blocks S wt
  have unif (i) : (S i).card = 3 := uniform U p hy i
  have hJ : IsUniform J 3 := fun e => unif e.1
  have hlin : LinearSupports J := fun e f hn =>
    linear U p lin e.1 f.1 (fun h => hn (congrArg S h))
  have hw (e : LabelsOf wt) : supportMultiplicity J e = wt e.1 :=
    block_mult (injective U p hy lin) wt e
  have hcap (e) : supportMultiplicity J e ≤ u := by
    rw [hw]
    rcases e with ⟨y | (⟨x,i⟩ | ⟨x,j,i,t⟩),_⟩
    · exact hu
    · exact group_le _ _ _
    · exact cell_bound _ _ _ _ _
  have lift (b a) (hc : HasProperEdgeColoring (replicateEdges H b) a) :
      HasProperEdgeColoring (replicateEdges J b) a :=
    (block_colors unif wt b a).mpr
      (lift_color hp huD hm hr (rep_min hmax hc) ((colH b a).mp hc))
  have hdouble := (double_iff hJ).mpr (lift _ _ ((double_iff h₃).mp hcov))
  have hdeg (v : V) : vertexDeg H v ≤ vertexDeg J (old v) := by
    have he : vertexDeg H v =
        ∑ i, mark (v ∈ base U p i) * baseWeight m i := by
      rw [vertex_sum,← sum_partition (index H M) (fun e => mark (v ∈ H.support e))]
      refine sum_congr rfl fun i _ => ?_
      have h (e) (he : e ∈ univ.filter (fun e => index H M e = i)) :
          mark (v ∈ H.support e) = mark (v ∈ base U p i) := by
        rw [← (mem_filter.mp he).2]
        unfold index
        split
        · rename_i hx
          change _ = mark (v ∈ univ.image (p ⟨H.support e,hx⟩))
          rw [hp']
        · rfl
      rw [sum_congr rfl h,sum_const,smul_eq_mul,index_size,mul_comm]
    rw [he,block_degree,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
    apply Nat.add_le_add
    · refine sum_le_sum fun y _ => ?_
      simp [base,baseWeight,S,support,wt,weight,old]
    · apply le_trans _ (Nat.le_add_left _ _)
      rw [Fintype.sum_prod_type]
      refine sum_le_sum fun x _ => ?_
      by_cases hv : v ∈ base U p (.inr x)
      · rw [mark_of hv,one_mul]
        obtain ⟨j,_,rfl⟩ := mem_image.mp hv
        rw [Fintype.sum_prod_type]
        apply le_trans _ (one_term _ j)
        rw [Fintype.sum_prod_type]
        change m x ≤ _
        rw [← group_sum ((hm x).trans hr)]
        refine sum_le_sum fun i _ => ?_
        apply le_trans _ (one_term _ none)
        change group (m x) u i ≤ mark (old (p x j) ∈ wire p x j i none) * group (m x) u i
        rw [mark_of (show old (p x j) ∈ wire p x j i none from mem_insert_self ..),one_mul]
      · rw [mark_not hv,zero_mul]; exact Nat.zero_le _
  obtain ⟨v,hv⟩ := hmax.2
  have hmax' : HasMaxDegree J D :=
    ⟨cover_max hdouble,old v,le_antisymm (cover_max hdouble _) (hv.ge.trans (hdeg v))⟩
  refine ⟨Ground V (↥M) r,LabelsOf wt,inferInstance,inferInstance,inferInstance,inferInstance,
    J,hJ,hmax',⟨part p π,fun e => trip U p π (fun y => hπ _ y.property) e.1⟩,
    hdouble,hlin,hcap,?_,?_,?_⟩
  · rintro ⟨e,he,heq⟩
    let x : ↥M := ⟨H.support e,he⟩
    let i : Block (Keep H M) (↥M) r := .inr (.inl (x,0))
    have hw' : wt i = u := by
      change group (supportMultiplicity H e) u (0 : Fin r) = u
      rw [heq,first huD]
    let f : LabelsOf wt := ⟨i,⟨0,by rw [hw']; omega⟩⟩
    exact disjoint_codegrees hJ hlin hcap ⟨f,((hw f).trans hw').ge⟩
  · intro b _ a
    refine ⟨lift _ _,fun hc => (colH _ _).mpr ?_⟩
    have hs' (v : V) : (∑ x, mark (v ∈ univ.image (p x))) ≤ s := by
      simp_rw [hp']
      rw [mark_fiber M (fun S => v ∈ S)]
      exact hs v
    exact project_color hy hp hs' huD hm hr ((block_colors unif wt b a).mp hc)
  · simpa only [Fintype.card_coe] using (ground_size (V := V) (X := ↥M) hle)

theorem existence : SpecGate.kahn_transfer_lemma := by
  intro V E fv dv fe de H D u s hd hu hD h₃ hm hc M hM hs ht hl _r
  obtain ⟨W,F,fw,dw,ff,df,J,hj,hj',tp,dc,lin,cap,eq,colors,_⟩ :=
    transfer hd hu hD h₃ hm hc hM hs ht hl
  exact ⟨W,F,fw,dw,ff,df,J,hj,hj',tp,dc,lin,cap,eq,colors⟩

end KahnDisproof.Replacement
