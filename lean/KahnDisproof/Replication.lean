module

public import KahnDisproof.Palette

@[expose] public section

/-!
An exact palette at a block contains one color per labelled copy.
The conversion between palettes and ordinary colorings also applies to
unreplicated blocks. No assertion about distinctness of supports is needed.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof

variable {V E B : Type} [DecidableEq V] {H : MultiHypergraph V E} {a b D : ℕ}

def Compatible (S : B → Finset V) (C : B → Finset (Fin a)) : Prop :=
  ∀ i j, i ≠ j → ∀ v, v ∈ S i → v ∈ S j → Disjoint (C i) (C j)

def Palettes (S : B → Finset V) (w : B → ℕ) (b a : ℕ) : Prop :=
  ∃ C : B → Finset (Fin a), (∀ i, (C i).card = b * w i) ∧ Compatible S C

theorem triple_nonempty (hu : IsUniform H 3) (e : E) : (H.support e).Nonempty :=
  card_pos.mp (by rw [hu e]; decide)

theorem palette_iff [Fintype E] [DecidableEq B] (hu : IsUniform H 3)
    (S : B → Finset V) (w : B → ℕ) (p : E → B)
    (ht : ∀ e, H.support e = S (p e))
    (hw : ∀ i, (univ.filter (fun e => p e = i)).card = w i) :
    HasProperEdgeColoring (replicateEdges H b) a ↔ Palettes S w b a := by
  let U := fun i => univ.filter (fun e : E × Fin b => p e.1 = i)
  have mem (i : B) (e : E × Fin b) : e ∈ U i ↔ p e.1 = i := by simp [U]
  have size (i : B) : (U i).card = b * w i := by
    have he : U i = (univ.filter (fun e => p e = i)) ×ˢ univ := by
      ext; simp [U]
    rw [he,card_product,hw,card_univ,Fintype.card_fin,mul_comm]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨fun i => (U i).image c, ?_, ?_⟩
    · intro i
      refine (card_image_of_injOn ?_).trans (size i)
      intro e he f hf h
      obtain ⟨v,hv⟩ := triple_nonempty hu e.1
      have heq : H.support f.1 = H.support e.1 := by
        rw [ht,ht,(mem i e).mp he,(mem i f).mp hf]
      by_contra hn
      exact disjoint_left.mp (hc e f hn h) hv (heq.symm ▸ hv : v ∈ H.support f.1)
    · intro i j hn v hi hj
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      obtain ⟨f,hf,heq⟩ := mem_image.mp hy
      have h₁ := (mem _ _).mp he
      have h₂ := (mem _ _).mp hf
      have hne : e ≠ f := by rintro rfl; exact hn (h₁.symm.trans h₂)
      exact disjoint_left.mp (hc e f hne heq.symm)
        (show v ∈ H.support e.1 by rw [ht,h₁]; exact hi)
        (show v ∈ H.support f.1 by rw [ht,h₂]; exact hj)
  · rintro ⟨C,hC,hp⟩
    let g := fun i => (U i).equivOfCardEq ((size i).trans (hC i).symm)
    let c := fun e : E × Fin b => (g (p e.1) ⟨e,(mem _ _).mpr rfl⟩).val
    have atGroup (e : E × Fin b) (i : B) (he : p e.1 = i) :
        c e = (g i ⟨e,(mem i e).mpr he⟩).val := by subst i; rfl
    refine ⟨c,fun e f hn h => disjoint_left.mpr fun {v} he hf => ?_⟩
    by_cases hi : p e.1 = p f.1
    · rw [atGroup e _ hi,atGroup f _ rfl] at h
      exact hn (congrArg Subtype.val ((g _).injective (Subtype.ext h)))
    · have hh := hp _ _ hi v ((ht e.1) ▸ (show v ∈ H.support e.1 from he))
        ((ht f.1) ▸ (show v ∈ H.support f.1 from hf))
      exact disjoint_left.mp hh
        (g _ ⟨e,(mem _ _).mpr rfl⟩).property
        (show c e ∈ C (p f.1) by rw [h]; exact (g _ ⟨f,(mem _ _).mpr rfl⟩).property)

theorem rep_one : HasProperEdgeColoring (replicateEdges H 1) a ↔
    HasProperEdgeColoring H a := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨fun e => c (e,0),fun e f hn h =>
      hc _ _ (fun he => hn (congrArg Prod.fst he)) h⟩
  · rintro ⟨c,hc⟩
    exact ⟨fun e => c e.1,fun e f hn h =>
      hc _ _ (fun he => hn (Prod.ext he (Subsingleton.elim _ _))) h⟩

theorem rep_degree [Fintype E] (H : MultiHypergraph V E) (b : ℕ) (v : V) :
    vertexDeg (replicateEdges H b) v = b * vertexDeg H v := by
  rw [vertex_sum,vertex_sum,Fintype.sum_prod_type]
  simp only [replicateEdges,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_sum]

theorem rep_min [Fintype E] (hd : HasMaxDegree H D)
    (hc : HasProperEdgeColoring (replicateEdges H b) a) : b * D ≤ a := by
  obtain ⟨v,hv⟩ := hd.2
  simpa only [rep_degree,hv] using color_degree hc v

theorem double_iff [Fintype E] [DecidableEq E] (hu : IsUniform H 3) :
    DoubleCover H D ↔ HasProperEdgeColoring (replicateEdges H 2) (2 * D) := by
  rw [palette_iff hu H.support (fun _ => 1) id (fun _ => rfl) (by intro i; simp [Finset.filter_eq'])]
  constructor
  · rintro ⟨M,hm,he⟩
    refine ⟨fun e => univ.filter (fun i => e ∈ M i),fun e => (he e).trans (mul_one 2).symm,?_⟩
    intro e f hn v hv hw
    exact disjoint_left.mpr fun {i} h₁ h₂ =>
      disjoint_left.mp (hm i e (mem_filter.mp h₁).2 f (mem_filter.mp h₂).2 hn) hv hw
  · rintro ⟨C,hc,hp⟩
    refine ⟨fun i => univ.filter (fun e => i ∈ C e),?_,?_⟩
    · intro i e he f hf hn
      exact disjoint_left.mpr fun {v} hv hw =>
        disjoint_left.mp (hp e f hn v hv hw) (mem_filter.mp he).2 (mem_filter.mp hf).2
    · intro e
      have h : univ.filter (fun i => e ∈ univ.filter (fun x => i ∈ C x)) = C e := by
        ext; simp
      rw [h,hc,mul_one]

theorem cover_max [Fintype E] [DecidableEq E] (h : DoubleCover H D) (v : V) :
    vertexDeg H v ≤ D := by
  obtain ⟨M,hm,he⟩ := h
  have hf : HasFractionalEdgeColoring H D := half_cover (fun i e => e ∈ M i)
    (fun i => (assignment_bound H _).mpr (fun e f hn he hf => hm i e he f hf hn))
    (fun e => by rw [mark_sum,he]) (Fintype.card_fin _)
  exact_mod_cast fractional_degree hf v

theorem cover_perfect [Fintype E] [DecidableEq E] (h : DoubleCover H D)
    (hd : ∀ v, vertexDeg H v = D) : PerfectDoubleCover H D := by
  obtain ⟨M,hm,he⟩ := h
  refine ⟨M,hm,?_,he⟩
  intro i v
  let f := fun j => ∑ e, mark (v ∈ H.support e ∧ e ∈ M j)
  have hf (j) : f j ≤ 1 := (assignment_bound H (· ∈ M j)).mpr
    (fun e g hn he hg => hm j e he g hg hn) v
  have hsum : ∑ j, f j = 2 * D := by
    unfold f
    rw [sum_comm]
    have h₂ (e : E) : ∑ j, mark (e ∈ M j) = 2 := by rw [mark_sum,he]
    simp only [mark_and,← mul_sum,h₂,← sum_mul,← vertex_sum,hd,mul_comm D]
  have hi : f i = 1 := by
    by_contra hn
    have ht := sum_lt_sum (s := univ) (fun j _ => hf j) ⟨i,mem_univ _,lt_of_le_of_ne (hf i) hn⟩
    rw [hsum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_one] at ht
    exact (lt_irrefl _ ht)
  unfold f at hi
  rw [mark_sum] at hi
  obtain ⟨e,hv⟩ := card_pos.mp (hi.symm ▸ Nat.zero_lt_one)
  exact ⟨e,(mem_filter.mp hv).2.2,(mem_filter.mp hv).2.1⟩

theorem disjoint_codegrees [Fintype E] (hu : IsUniform H 3) (hl : LinearSupports H)
    (hc : ∀ e, supportMultiplicity H e ≤ a) (hw : ∃ e, a ≤ supportMultiplicity H e) :
    HasCodegree H 2 a ∧ HasCodegree H 3 a := by
  obtain ⟨e,he⟩ := hw
  have upper (S : Finset V) (hs : 2 ≤ S.card) : degOn H S ≤ a := by
    by_cases h : ∃ f, S ⊆ H.support f
    · obtain ⟨f,hf⟩ := h
      apply le_trans _ (hc f)
      refine card_le_card fun g hg => mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra hn
      have hle := card_le_card (subset_inter (mem_filter.mp hg).2 hf)
      have := hl _ _ hn
      omega
    · have hem : univ.filter (fun f => S ⊆ H.support f) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun f hf => h ⟨f,(mem_filter.mp hf).2⟩
      simp [degOn,hem]
  have code (j : ℕ) (h₁ : 2 ≤ j) (h₂ : j ≤ 3) : HasCodegree H j a := by
    obtain ⟨T,ht,hj⟩ := exists_subset_card_eq (s := H.support e) (h₂.trans_eq (hu e).symm)
    refine ⟨fun S hs => upper S (h₁.trans_eq hs.symm),T,hj,
      le_antisymm (upper T (h₁.trans_eq hj.symm)) (he.trans ?_)⟩
    refine card_le_card fun f hf => mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [(mem_filter.mp hf).2]; exact ht
  exact ⟨code 2 le_rfl (by decide),code 3 (by decide) le_rfl⟩

end KahnDisproof
