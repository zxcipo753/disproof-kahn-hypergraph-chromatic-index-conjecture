module

public import KahnDisproof.Transversal

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Transversal

variable {V E : Type} [DecidableEq V] [Fintype E] {H : MultiHypergraph V E}
  {a b D u : ℕ}

theorem restrict_color (h : HasProperEdgeColoring (replicateEdges (graph H D) b) a) :
    HasProperEdgeColoring (replicateEdges H b) a := by
  obtain ⟨c,hc⟩ := h
  let g := fun z : E × Fin b => ((Sum.inl ((0 : Layer D),z.1) : Job H D),z.2)
  have hi : Function.Injective g := by
    rintro ⟨e,i⟩ ⟨f,j⟩; simp [g]
  refine ⟨fun z => c (g z),fun e f hn he => disjoint_left.mpr fun {v} hv hw => ?_⟩
  exact disjoint_left.mp (hc _ _ (hi.ne hn) he)
    ((mem_copy H 0 0 e.1 v).mpr ⟨rfl,hv⟩) ((mem_copy H 0 0 f.1 v).mpr ⟨rfl,hw⟩)

theorem extend_color (hd : HasMaxDegree H D)
    (hc : HasProperEdgeColoring (replicateEdges H b) a) :
    HasProperEdgeColoring (replicateEdges (graph H D) b) a := by
  have ha := rep_min hd hc
  obtain ⟨c,hc⟩ := hc
  let T := fun v => univ.filter (fun e : E × Fin b => v ∈ H.support e.1)
  let free := fun v => ((T v).image c)ᶜ
  have enough (v : V) : Nonempty ((Slope H D v × Fin b) ↪ ↥(free v)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
    have ht : (T v).card = b * vertexDeg H v := by
      change (univ.filter (fun e => v ∈ (replicateEdges H b).support e)).card = _
      rw [← rep_degree,vertex_sum,mark_sum]
    have hm : ((T v).image c).card ≤ b * vertexDeg H v := card_image_le.trans_eq ht
    unfold free; rw [mul_comm,Nat.mul_sub,card_compl,Fintype.card_fin]
    omega
  let f := fun v => Classical.choice (enough v)
  let C : Job H D × Fin b → Fin a := fun e => match e.1 with
    | .inl z => c (z.2,e.2)
    | .inr d => (f d.1.1 (d.1.2,e.2)).val
  have mixed' (x : Layer D) (e : E) (i : Fin b) (d : Cross H D) (j : Fin b)
      (he : c (e,i) = (f d.1.1 (d.1.2,j)).val) :
      Disjoint ((graph H D).support (.inl (x,e))) (line H d) := by
    apply disjoint_left.mpr
    rintro ⟨y,v⟩ hv hw
    have hh := ((mem_copy H _ _ _ _).mp hv).2
    have h := ((mem_line H _ _).mp hw).1
    exact mem_compl.mp (f d.1.1 (d.1.2,j)).property
      (mem_image.mpr ⟨(e,i),mem_filter.mpr ⟨mem_univ _,h.symm ▸ hh⟩,he⟩)
  refine ⟨C,?_⟩
  rintro ⟨⟨x,e⟩ | ⟨⟨v,k⟩,x⟩,i⟩ ⟨⟨y,g⟩ | ⟨⟨w,l⟩,y⟩,j⟩ hn he
  · apply disjoint_left.mpr
    rintro ⟨z,v⟩ h₁ h₂
    obtain ⟨hx,hv⟩ := (mem_copy H _ _ _ _).mp h₁
    obtain ⟨hy,hw⟩ := (mem_copy H _ _ _ _).mp h₂
    have hne : (e,i) ≠ (g,j) := by grind
    exact disjoint_left.mp (hc _ _ hne he) hv hw
  · exact mixed' x e i (⟨w,l⟩,y) j he
  · exact (mixed' y g j (⟨v,k⟩,x) i he.symm).symm
  · apply disjoint_left.mpr
    rintro ⟨z,u⟩ h₁ h₂
    obtain ⟨hv,hx⟩ := (mem_line H _ _).mp h₁
    obtain ⟨hw,hy⟩ := (mem_line H _ _).mp h₂
    change v = u at hv
    change w = u at hw
    subst v
    subst w
    have heq : (k,i) = (l,j) := (f u).injective (Subtype.ext he)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    have hxy : x = y := add_right_cancel (hx.trans hy.symm)
    exact hn (by rw [hxy])

variable [Fintype V]

theorem copy_fiber (hu : IsUniform H 3) (x : Layer D) (e : E) :
    supportMultiplicity (graph H D) (.inl (x,e)) = supportMultiplicity H e := by
  let f := fun e : E => (Sum.inl (x,e) : Job H D)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)
  let T := univ.filter (fun g => H.support g = H.support e)
  have he : univ.filter (fun g => (graph H D).support g = (graph H D).support (f e)) =
      T.image f := by
    ext g
    constructor
    · intro h
      have hs := (mem_filter.mp h).2
      rcases g with ⟨y,k⟩ | d
      · obtain ⟨v,hv⟩ := triple_nonempty hu e
        have hmem : (x,v) ∈ (graph H D).support (.inl (y,k)) := by
          rw [hs]; exact (mem_copy H _ _ _ _).mpr ⟨rfl,hv⟩
        have hy : y = x := ((mem_copy H _ _ _ _).mp hmem).1
        subst y
        refine mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
        ext z
        have hz := congrArg (fun S : Finset (Layer D × V) => (x,z) ∈ S) hs
        simpa only [f,mem_copy,eq_self,true_and] using Iff.of_eq hz
      · have hle := mixed H x e d
        change line H d = (graph H D).support (.inl (x,e)) at hs
        rw [← hs,inter_self,line_card] at hle
        omega
    · intro h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,congrArg (fun S => S.image (Prod.mk x)) (mem_filter.mp hk).2⟩
  exact (congrArg Finset.card he).trans (card_image_of_injective _ hf)

theorem cap (hu : IsUniform H 3) (h : ∀ e, supportMultiplicity H e ≤ u)
    (h₁ : 1 ≤ u) (e : Job H D) : supportMultiplicity (graph H D) e ≤ u := by
  rcases e with ⟨x,e⟩ | d
  · rw [copy_fiber hu]; exact h _
  apply le_trans _ h₁
  have one (t : Job H D) (he : (graph H D).support t = (graph H D).support (.inr d)) :
      t = .inr d := by
    change _ = line H d at he
    rcases t with ⟨x,k⟩ | c
    · have hh := mixed H x k d
      rw [he,inter_self,line_card] at hh; omega
    · by_contra hn
      have hcd : c ≠ d := fun h => hn (by rw [h])
      have hh := lines H c d hcd
      change line H c = line H d at he
      rw [he,inter_self,line_card] at hh; omega
  exact card_le_one.mpr fun t ht w hw =>
    (one t (mem_filter.mp ht).2).trans (one w (mem_filter.mp hw).2).symm

omit [DecidableEq V] in
theorem order (h : 1 ≤ D) :
    Fintype.card (Layer D × V) ≤ 9 * D * Fintype.card V := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (by omega)

end KahnDisproof.Transversal

namespace KahnDisproof
variable {V E : Type} [DecidableEq V] {H : MultiHypergraph V E} {a b D : ℕ}

theorem add_colors {k l : ℕ}
    (ha : HasProperEdgeColoring (replicateEdges H k) a)
    (hb : HasProperEdgeColoring (replicateEdges H l) b) :
    HasProperEdgeColoring (replicateEdges H (k+l)) (a+b) := by
  obtain ⟨c,hc⟩ := ha
  obtain ⟨d,hd⟩ := hb
  let f : E × (Fin k ⊕ Fin l) → Fin a ⊕ Fin b := fun z => match z.2 with
    | .inl i => .inl (c (z.1,i))
    | .inr j => .inr (d (z.1,j))
  let g := Equiv.prodCongr (Equiv.refl E) (finSumFinEquiv (m := k) (n := l)).symm
  have ok : ∀ x y, x ≠ y → f x = f y → Disjoint (H.support x.1) (H.support y.1) := by
    rintro ⟨e,i | i⟩ ⟨t,j | j⟩ hn he
    · exact hc (e,i) (t,j) (by grind) (Sum.inl.inj he)
    · cases he
    · cases he
    · exact hd (e,i) (t,j) (by grind) (Sum.inr.inj he)
  exact ⟨fun x => finSumFinEquiv (f (g x)),fun x y hn h =>
    ok _ _ (g.injective.ne hn) (finSumFinEquiv.injective h)⟩

variable [Fintype E] [DecidableEq E]

theorem even_colors (hu : IsUniform H 3) (h : DoubleCover H D) (he : Even b) :
    HasProperEdgeColoring (replicateEdges H b) (b * D) := by
  obtain ⟨t,rfl⟩ := he
  induction t with
  | zero => exact ⟨fun e => Fin.elim0 e.2,fun e => Fin.elim0 e.2⟩
  | succ t ih =>
    rw [show t.succ + t.succ = t + t + 2 by omega,add_mul]
    exact add_colors ih ((double_iff hu).mp h)

theorem odd_colors (hu : IsUniform H 3) (h : DoubleCover H D)
    (hc : HasProperEdgeColoring H (D + a)) (ho : Odd b) :
    HasProperEdgeColoring (replicateEdges H b) (b * D + a) := by
  obtain ⟨t,rfl⟩ := ho
  rw [add_mul,one_mul,add_assoc]
  exact add_colors (even_colors hu h (even_two_mul t)) (rep_one.mpr hc)

theorem rep_exact (h : DoubleCover H D) (hd : HasMaxDegree H D) (b : ℕ) :
    HasExactFractionalChromaticIndex (replicateEdges H b) (↑(b * D : ℕ)) := by
  have hm : HasMaxDegree (replicateEdges H b) (b * D) := by
    obtain ⟨v,hv⟩ := hd.2
    refine ⟨fun w => ?_,v,by rw [rep_degree,hv]⟩
    rw [rep_degree]; exact Nat.mul_le_mul_left _ (hd.1 _)
  apply exact_of_degree hm
  obtain ⟨M,hM,he⟩ := h
  let p := fun (r : Fin b × Fin (2*D)) (e : E × Fin b) => e.2 = r.1 ∧ e.1 ∈ M r.2
  refine half_cover p ?_ ?_ ?_
  · intro i
    apply (assignment_bound _ _).mpr
    rintro ⟨x,j⟩ ⟨y,k⟩ hn ⟨hj,hx⟩ ⟨hk,hy⟩
    exact hM i.2 _ hx _ hy (by grind)
  · intro e
    rw [Fintype.sum_prod_type]
    simp only [p,mark_and,← mul_sum,← sum_mul,sum_mark_eq,one_mul]
    rw [mark_sum,he]
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; ring

end KahnDisproof
