module

public import KahnDisproof.Moment

@[expose] public section

/-!
For degree greater than eight the two multiplicity predicates
identify precisely the retained variable jobs and the Petersen jobs.
The light conflict bound uses the sum of the two endpoint degrees
with the job itself removed from each star.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Gadget

open Ports Tests Petersen

variable {q : ℕ}
abbrev G (q : ℕ) := graph (trim q)
abbrev isH (q : ℕ) (e : Job (trim q)) := 3 * q ≤ 8 * supportMultiplicity (G q) e
abbrev isL (q : ℕ) (e : Job (trim q)) := supportMultiplicity (G q) e = 1
abbrev HJob (q : ℕ) := {e // isH q e}
abbrev LJob (q : ℕ) := {e // isL q e}
abbrev HG (q : ℕ) := restrict (G q) (isH q)
abbrev LG (q : ℕ) := restrict (G q) (isL q)

theorem heavy_kept (h : Heavy (trim q)) : isH q (.inl h) := by
  have hk := h.2.1.property.2
  have hm := node_multiplicity (trim q) h
  rw [group_size, ite_eq_left hk] at hm
  have ht : q ≤ 8 * (selected h.1).card := of_decide_eq_true hk
  unfold isH G
  omega

theorem light_single (l : Light q) : isL q (.inr l) := by
  have he (e : Job (trim q)) :
      (G q).support e = (G q).support (.inr l) ↔ e = .inr l := by
    constructor
    · intro h
      have ht : extra l ∈ (G q).support e := by
        rw [h]; exact (extra_mem l l).mpr rfl
      rcases e with a | b
      · exact (extra_not_node l a.1 ht).elim
      · exact congrArg Sum.inr ((extra_mem l b).mp ht).symm
    · rintro rfl; rfl
  unfold isL supportMultiplicity
  rw [← mark_sum]
  simp only [he, mark_eq_sum]

theorem multiplicities (e : Job (trim q)) : isL q e ∨ isH q e := by
  rcases e with h | l
  · exact Or.inr (heavy_kept h)
  · exact Or.inl (light_single l)

theorem heavy_repr (hq : 8 < 3 * q) (e : HJob q) :
    ∃ h : Heavy (trim q), e.val = .inl h := by
  rcases e with ⟨h | l,he⟩
  · exact ⟨h,rfl⟩
  · have hl := light_single l
    unfold isL at hl
    unfold isH at he
    omega

theorem light_repr (hq : 8 < 3 * q) (e : LJob q) :
    ∃ l : Light q, e.val = .inr l := by
  rcases e with ⟨h | l,he⟩
  · have hh := heavy_kept h
    unfold isL at he
    unfold isH at hh
    omega
  · exact ⟨l,rfl⟩

def lightEquiv (hq : 8 < 3 * q) : LJob q ≃ Light q where
  toFun e := (light_repr hq e).choose
  invFun l := ⟨.inr l,light_single l⟩
  left_inv e := Subtype.ext (light_repr hq e).choose_spec.symm
  right_inv l := Sum.inr.inj (light_repr hq ⟨.inr l,light_single l⟩).choose_spec.symm

theorem light_support (hq : 8 < 3 * q) (e : LJob q) :
    (LG q).support e = lightSupp (lightEquiv hq e) := by
  change (G q).support e.val = _
  rw [(light_repr hq e).choose_spec]; rfl

theorem heavy_exact (q : ℕ) : HasExactFractionalChromaticIndex (HG q) (↑(3*q : ℕ)) := by
  let f := fun g : Labels (trim q) (witnessNode q) =>
    (⟨.inl ⟨witnessNode q,g⟩,heavy_kept _⟩ : HJob q)
  have hf : Function.Injective f := by
    intro g h he
    exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj (congrArg Subtype.val he))).2
  have hd := parallel_lower (HG q) (trim q) (trim_retained q) f hf (fun _ => rfl)
  exact (saturated_support (fractional_restrict (trim q) (isH q)) _
    (node_size _) (by decide) hd).2.2

theorem heavy_color (hq : 8 < 3 * q) : HasProperEdgeColoring (HG q) (3*q) := by
  choose h hh using heavy_repr hq
  let idx : (Fin q × Fin 3) ≃ Fin (3*q) :=
    Fintype.equivOfCardEq (by simp [mul_comm])
  refine ⟨fun e => idx ((h e).2.1.val,(h e).2.2), ?_⟩
  intro e f hne he
  have ha := idx.injective he
  obtain ⟨m,hm⟩ := tag_onto (h e).2.2
  let r : Round q := ((h e).2.1.val,m)
  have he' : schedule (trim q) r e.val := by rw [hh e]; exact ⟨rfl,hm⟩
  have hf' : schedule (trim q) r f.val := by
    rw [hh f]
    exact ⟨congrArg Prod.fst ha, hm.trans (congrArg Prod.snd ha)⟩
  exact (assignment_bound (G q) (schedule (trim q) r)).mp (schedule_ok (trim q) r) e.val f.val
    (fun hn => hne (Subtype.ext hn)) he' hf'

theorem heavy_incidence (hq : 8 < 3 * q) (v : KahnVert q) :
    ((univ.image (HG q).support).filter (fun S => v ∈ S)).card ≤ 4 := by
  apply le_trans _ (card_image_le.trans (star_bound v) :
    ((nStar v).image nodeSupp).card ≤ 4)
  apply card_le_card
  intro S hs
  obtain ⟨hs,hv⟩ := mem_filter.mp hs
  obtain ⟨e,_,rfl⟩ := mem_image.mp hs
  obtain ⟨h,hh⟩ := heavy_repr hq e
  have he : (HG q).support e = nodeSupp h.1 := by
    change (G q).support e.val = _
    rw [hh]; rfl
  rw [he] at hv ⊢
  exact mem_image.mpr ⟨h.1,(node_mem v h.1).mp hv,rfl⟩

theorem light_simple (hq : 8 < 3 * q) : IsSimple (LG q) := by
  intro e f he
  rw [light_support hq, light_support hq] at he
  apply (lightEquiv hq).injective
  apply (extra_mem _ _).mp
  rw [← he]
  exact (extra_mem _ _).mpr rfl

theorem common {l t : Light q} (hne : l ≠ t) {v : KahnVert q}
    (hl : v ∈ lightSupp l) (ht : v ∈ lightSupp t) :
    (v = ep (lo l) ∧ touch (lo l) t) ∨ (v = ep (hi l) ∧ touch (hi l) t) := by
  simp only [lightSupp, mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · exact Or.inl ⟨rfl,(ep_mem _ _).mp ht⟩
  · exact Or.inr ⟨rfl,(ep_mem _ _).mp ht⟩
  · exact (hne ((extra_mem _ _).mp ht)).elim

theorem light_linear (hq : 8 < 3 * q) : IsLinear (LG q) := by
  intro e f hne
  rw [light_support hq, light_support hq]
  have hn := (lightEquiv hq).injective.ne hne
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
  obtain ⟨h₃,h₄⟩ := mem_inter.mp hy
  rcases common hn h₁ h₂ with ⟨rfl,ha⟩ | ⟨rfl,ha⟩ <;>
    rcases common hn h₃ h₄ with ⟨rfl,hb⟩ | ⟨rfl,hb⟩
  · rfl
  · exact (hn (both_ends _ _ ha hb)).elim
  · exact (hn (both_ends _ _ hb ha)).elim
  · rfl

theorem light_deg (hq : 8 < 3 * q) (x : Endpoint q) :
    vertexDeg (LG q) (ep x) = 3 * (C x.1).card := by
  rw [vertex_sum]
  simp_rw [light_support hq, ep_mem]
  exact (Equiv.sum_comp (lightEquiv hq) (fun l => mark (touch x l))).trans (light_degree x)

theorem light_exact (hq : 8 < 3 * q) :
    HasExactFractionalChromaticIndex (LG q) (↑(3*q : ℕ)) := by
  let x : Endpoint q := (fun _ => 0, 0)
  have he : C x.1 = univ := by ext; simp [x]
  have hd := light_deg hq x
  rw [he, card_univ, Fintype.card_fin] at hd
  refine ⟨fractional_restrict (trim q) (isL q), fun F hf => ?_⟩
  simpa only [hd] using fractional_degree hf (ep x)

def neighbors (e : LJob q) (x : Endpoint q) :=
  (univ.filter (fun f => ep x ∈ (LG q).support f)).erase e

theorem neighbors_card (hq : 8 < 3 * q) (e : LJob q) (x : Endpoint q)
    (hx : touch x (lightEquiv hq e)) :
    (neighbors e x).card + 1 = 3 * (C x.1).card := by
  have he : e ∈ univ.filter (fun f => ep x ∈ (LG q).support f) :=
    mem_filter.mpr ⟨mem_univ _, by rw [light_support hq, ep_mem]; exact hx⟩
  rw [← light_deg hq, vertex_sum, mark_sum]
  exact card_erase_add_one he

theorem light_list (hq : 8 < 3 * q) : HasListEdgeColoring (LG q) (3*q + 2) := by
  apply greedy_list (d := 3*q + 1)
  intro e
  let l := lightEquiv hq e
  have hs : conflicts (LG q) e ⊆ neighbors e (lo l) ∪ neighbors e (hi l) := by
    intro f hf
    obtain ⟨hne,hd⟩ := (mem_filter.mp hf).2
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hd
    rw [light_support hq] at hx
    have ht := hy
    rw [light_support hq] at ht
    rcases common ((lightEquiv hq).injective.ne hne.symm) hx ht with
      ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact mem_union_left _ (mem_erase.mpr ⟨hne,mem_filter.mpr ⟨mem_univ _,hy⟩⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hne,mem_filter.mpr ⟨mem_univ _,hy⟩⟩)
  have ha := neighbors_card hq e (lo l) (Or.inl rfl)
  have hb := neighbors_card hq e (hi l) (Or.inr rfl)
  have hu := card_union_add_card_inter (C (lo l).1) (C (hi l).1)
  rw [unique_mode, card_singleton] at hu
  have hle := card_le_card (subset_univ (C (lo l).1 ∪ C (hi l).1))
  rw [card_univ, Fintype.card_fin] at hle
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by omega))

end KahnDisproof.Gadget
