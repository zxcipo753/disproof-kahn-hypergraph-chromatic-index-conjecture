module

public import KahnDisproof.Replication

@[expose] public section

/-!
The odd modulus is 2D+1. Doubled slopes are already below the modulus,
so uniqueness of slopes at two common points needs no primality assumption.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Transversal

abbrev Y (D : ℕ) := Fin (2 * D + 1)
abbrev Layer (D : ℕ) := Fin 3 × Y D

variable {D : ℕ}

def embed (i : Fin D) : Y D := ⟨i.val,by omega⟩
def offset (i : Fin D) : Fin 3 → Y D := ![0,embed i,embed i + embed i]

theorem double_unique {i j : Fin D} (h : embed i + embed i = embed j + embed j) : i = j := by
  have he := congrArg Fin.val h
  rw [Fin.val_add,Fin.val_add] at he
  change (i.val + i.val) % (2*D+1) = (j.val + j.val) % (2*D+1) at he
  rw [Nat.mod_eq_of_lt (by omega : i.val + i.val < 2*D+1),
    Nat.mod_eq_of_lt (by omega : j.val + j.val < 2*D+1)] at he
  omega

theorem slope {i j : Fin D} {x y : Y D} {s t : Fin 3} (hne : s ≠ t)
    (hs : x + offset i s = y + offset j s)
    (ht : x + offset i t = y + offset j t) : i = j ∧ x = y := by
  have h₀₁ (a : x = y) (b : x + embed i = y + embed j) : i = j ∧ x = y := by
    rw [a] at b
    exact ⟨Fin.ext (congrArg (Fin.val : Y D → ℕ) (add_left_cancel b)),a⟩
  have h₀₂ (a : x = y) (b : x + (embed i + embed i) = y + (embed j + embed j)) :
      i = j ∧ x = y := by
    rw [a] at b
    exact ⟨double_unique (add_left_cancel b),a⟩
  have h₁₂ (a : x + embed i = y + embed j)
      (b : x + (embed i + embed i) = y + (embed j + embed j)) : i = j ∧ x = y := by
    rw [← add_assoc,← add_assoc,a] at b
    have h : i = j := Fin.ext (congrArg (Fin.val : Y D → ℕ) (add_left_cancel b))
    rw [h] at a
    exact ⟨h,add_right_cancel a⟩
  fin_cases s <;> fin_cases t <;> simp [offset] at hne hs ht <;> grind

variable {V E : Type} [DecidableEq V] [Fintype E] (H : MultiHypergraph V E)

abbrev Slope (D : ℕ) (v : V) := Fin (D - vertexDeg H v)
abbrev Cross (D : ℕ) := (Σ v, Slope H D v) × Y D
abbrev Job (D : ℕ) := (Layer D × E) ⊕ Cross H D

def angle (v : V) (i : Slope H D v) : Fin D := i.castLE (Nat.sub_le _ _)
def loc (c : Cross H D) (s : Fin 3) : Layer D × V :=
  ((s,c.2 + offset (angle H c.1.1 c.1.2) s),c.1.1)
def line (c : Cross H D) := univ.image (loc H c)

def graph (D : ℕ) : MultiHypergraph (Layer D × V) (Job H D) :=
  ⟨Sum.elim (fun e => (H.support e.2).image (Prod.mk e.1)) (line H)⟩

theorem loc_inj (c : Cross H D) : Function.Injective (loc H c) :=
  fun _ _ he => congrArg (fun v : Layer D × V => v.1.1) he

theorem line_card (c : Cross H D) : (line H c).card = 3 := by
  rw [line,card_image_of_injective _ (loc_inj H c),card_univ,Fintype.card_fin]

theorem mem_line (c : Cross H D) (z : Layer D × V) :
    z ∈ line H c ↔ c.1.1 = z.2 ∧ c.2 + offset (angle H c.1.1 c.1.2) z.1.1 = z.1.2 := by
  rcases z with ⟨⟨s,y⟩,v⟩
  simp [line,loc,and_comm]

theorem mem_copy (x y : Layer D) (e : E) (v : V) :
    (y,v) ∈ (graph H D).support (.inl (x,e)) ↔ x = y ∧ v ∈ H.support e := by
  simp [graph,and_comm]

theorem uniform (hu : IsUniform H 3) : IsUniform (graph H D) 3 := by
  rintro (⟨x,e⟩ | c)
  · have hi : Function.Injective (Prod.mk x : V → Layer D × V) :=
      fun _ _ h => congrArg Prod.snd h
    change ((H.support e).image (Prod.mk x)).card = 3
    rw [card_image_of_injective _ hi,hu]
  · exact line_card H c

theorem trip (ht : Tripartite H) : Tripartite (graph H D) := by
  obtain ⟨p,hp⟩ := ht
  refine ⟨fun z => z.1.1 + p z.2,?_⟩
  rintro (⟨x,e⟩ | c) j
  · obtain ⟨v,⟨hv,hj⟩,huniq⟩ := hp e (j - x.1)
    refine ⟨(x,v),⟨(mem_copy H _ _ _ _).mpr ⟨rfl,hv⟩,?_⟩,?_⟩
    · exact (add_comm _ _).trans (eq_sub_iff_add_eq.mp hj)
    · rintro ⟨y,w⟩ ⟨hm,he⟩
      obtain ⟨rfl,hw⟩ := (mem_copy H _ _ _ _).mp hm
      exact Prod.ext rfl (huniq w ⟨hw,eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he)⟩)
  · let s := j - p c.1.1
    refine ⟨loc H c s,⟨mem_image_of_mem _ (mem_univ s),sub_add_cancel _ _⟩,?_⟩
    rintro z ⟨hz,he⟩
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    exact congrArg (loc H c) (eq_sub_iff_add_eq.mpr he)

theorem lines (c d : Cross H D) (hn : c ≠ d) : (line H c ∩ line H d).card ≤ 1 := by
  apply card_le_one.mpr
  intro v hv w hw
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hv
  obtain ⟨h₃,h₄⟩ := mem_inter.mp hw
  obtain ⟨s,_,rfl⟩ := mem_image.mp h₁
  obtain ⟨t,_,rfl⟩ := mem_image.mp h₃
  by_cases he : s = t
  · rw [he]
  rcases c with ⟨⟨x,i⟩,y⟩
  rcases d with ⟨⟨z,k⟩,u⟩
  obtain ⟨hv,hs⟩ := (mem_line H _ _).mp h₂
  have ht := ((mem_line H _ _).mp h₄).2
  change z = x at hv
  subst z
  obtain ⟨hi,hy⟩ := slope (i := angle H x k) (j := angle H x i)
    (x := u) (y := y) he hs ht
  have hk : k = i := Fin.ext (congrArg (Fin.val : Fin D → ℕ) hi)
  exact (hn (by rw [hk,hy])).elim

theorem mixed (x : Layer D) (e : E) (c : Cross H D) :
    ((graph H D).support (.inl (x,e)) ∩ line H c).card ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨y,v⟩ hv ⟨z,w⟩ hw
  have hy := ((mem_copy H _ _ _ _).mp (mem_inter.mp hv).1).1
  have hz := ((mem_copy H _ _ _ _).mp (mem_inter.mp hw).1).1
  have hx := ((mem_line H _ _).mp (mem_inter.mp hv).2).1
  have ht := ((mem_line H _ _).mp (mem_inter.mp hw).2).1
  exact Prod.ext (hy.symm.trans hz) (hx.symm.trans ht)

theorem linear (hl : LinearSupports H) : LinearSupports (graph H D) := by
  rintro (⟨x,e⟩ | c) (⟨y,f⟩ | d) hn
  · apply card_le_one.mpr
    rintro ⟨z,v⟩ hv ⟨w,u⟩ hu
    simp only [mem_inter,mem_copy] at hv hu
    have he : H.support e ≠ H.support f := by
      intro h
      apply hn
      have hxy := hv.1.1.trans hv.2.1.symm
      simp [graph,h,hxy]
    have hx := card_le_one.mp (hl e f he)
    exact Prod.ext (hv.1.1.symm.trans hu.1.1)
      (@hx v (mem_inter.mpr ⟨hv.1.2,hv.2.2⟩) u (mem_inter.mpr ⟨hu.1.2,hu.2.2⟩))
  · exact mixed H x e d
  · rw [inter_comm]; exact mixed H y f c
  · exact lines H c d (fun h => hn (by rw [h]))

variable [Fintype V]

theorem degree (hd : HasMaxDegree H D) (z : Layer D × V) :
    vertexDeg (graph H D) z = D := by
  rcases z with ⟨x,v⟩
  have copy : (∑ u : Layer D × E, mark ((x,v) ∈ (graph H D).support (.inl u))) =
      vertexDeg H v := by
    rw [Fintype.sum_prod_type,vertex_sum]
    simp only [mem_copy,mark_and,← mul_sum,← sum_mul,mark_eq_sum,one_mul]
  have hit (w : V) (i : Slope H D w) :
      (∑ y : Y D, mark ((x,v) ∈ line H (⟨w,i⟩,y))) = mark (w = v) := by
    simp only [mem_line,mark_and,← mul_sum]
    have he : (∑ y : Y D, mark (y + offset (angle H w i) x.1 = x.2)) = 1 :=
      (Equiv.sum_comp (Equiv.addRight (offset (angle H w i) x.1))
        (fun y => mark (y = x.2))).trans (mark_eq_sum _)
    rw [he,mul_one]
  have cross : (∑ c : Cross H D, mark ((x,v) ∈ line H c)) = D - vertexDeg H v := by
    rw [Fintype.sum_prod_type,Fintype.sum_sigma]
    simp only [hit,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rw [sum_eq_single_of_mem v (mem_univ _)]
    · simp
    · intro w _ hw; simp [hw]
  rw [vertex_sum,Fintype.sum_sum_type,copy]
  exact (congrArg (_ + ·) cross).trans (Nat.add_sub_of_le (hd.1 v))

end KahnDisproof.Transversal
