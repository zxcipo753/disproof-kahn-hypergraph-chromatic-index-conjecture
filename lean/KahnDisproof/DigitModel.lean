module

public import KahnDisproof.DigitGround

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Digit

open Ports Tests Petersen

variable {q d m : ℕ} (a : Addr q d m) [NeZero d]

abbrev Atom := N d m ⊕ Lamp a

def support : Atom a → Finset (Vert a) := Sum.elim (nodeSupp a) (lightSupp a)
def weight (h : Fin q → Bool) : Atom a → ℕ
  | .inl n => ∑ i, units (h i) * onNode a i n
  | .inr l => mark (active (h l.1.1) l.2)

abbrev Jobs (h : Fin q → Bool) := LabelsOf (weight a h)
def system (h : Fin q → Bool) := blocks (support a) (weight a h)

theorem support_card (i : Atom a) : (support a i).card = 3 := by
  rcases i with n | l
  · exact node_size a n
  · exact light_size a l

theorem uniform (h : Fin q → Bool) : IsUniform (system a h) 3 :=
  fun e => support_card a e.1

theorem support_inj : Function.Injective (support a) := by
  have sep (n : N d m) (l : Lamp a) : nodeSupp a n ≠ lightSupp a l := by
    intro he
    apply extra_not_node a l n
    rw [he,extra_mem]
  rintro (n|l) (t|u) he
  · exact congrArg Sum.inl (node_injective a he)
  · exact (sep n u he).elim
  · exact (sep t l he.symm).elim
  · apply congrArg Sum.inr
    rw [← extra_mem a]
    change lightSupp a l = lightSupp a u at he
    rw [← he,extra_mem]

def load (f : Atom a → ℕ) (v : Vert a) := ∑ e, mark (v ∈ support a e) * f e

theorem split_load (f : Atom a → ℕ) (v : Vert a) :
    load a f v = (∑ n ∈ nStar a v, f (.inl n)) +
      ∑ l, mark (v ∈ lightSupp a l) * f (.inr l) := by
  rw [load,Fintype.sum_sum_type,← sum_on (nStar a v) (fun n => f (.inl n))]
  simp only [support,Sum.elim_inl,Sum.elim_inr,node_mem]

theorem link_load (f : Atom a → ℕ) (l : L d m) :
    load a f (.inl (.inl l)) =
      f (.inl (left l)) + f (.inl (right (wire name) l)) := by
  simp [split_load,nStar,lr_ne,lightSupp,extra,ep]

theorem eq_load (f : Atom a → ℕ) (t : Test d m) (r : Fin 5) :
    load a f (eqPt a (t,r)) = ∑ n ∈ row t r, f (.inl n) := by
  simp [split_load,eqPt,nStar,lightSupp,extra,ep]

theorem ep_load (f : Atom a → ℕ) (x : End d m) :
    load a f (ep a x) = f (.inl (readNode (.inr x))) +
      ∑ l, mark (hits a x l) * f (.inr l) := by
  rw [split_load]
  simp only [ep_mem]
  rw [show nStar a (ep a x) = {readNode (.inr x)} by rfl,sum_singleton]

def feasible (f : Atom a → ℕ) := ∀ v, load a f v ≤ 1
def hole (f : Atom a → ℕ) (s : Site d m) := 1 - load a f (.inl s)
def holes (f : Atom a → ℕ) := ∑ s, hole a f s

def planting (i : Fin q) (z : Bool) (P : Ed → Prop) : Atom a → ℕ
  | .inl n => onNode a i n * mark (z = true)
  | .inr l => mark (l.1.1 = i ∧ P l.2)

theorem site_load (i : Fin q) (z : Bool) (P : Ed → Prop) (s : Site d m) :
    load a (planting a i z P) (.inl s) =
    (match s with
    | .inl _ => mark (z = true)
    | .inr (.inl _) => mark (z = true)
    | .inr (.inr x) => mark (¬ free a x.1 i) * mark (z = true) +
      mark (free a x.1 i) * ∑ e, mark (x.2 ∈ ends e ∧ P e)) := by
  rcases s with l | (⟨t,r⟩ | x)
  · rw [link_load,planting,planting,← add_mul,linking,one_mul]
  · change load a _ (eqPt a (t,r)) = _
    rw [eq_load]
    simp only [planting,← sum_mul,partition,one_mul]
  · change load a _ (ep a x) = _
    rw [ep_load]
    have hh (l : Lamp a) :
        mark (hits a x l) * planting a i z P (.inr l) =
          mark (hits a x l ∧ l.1.1 = i ∧ P l.2) := (mark_and _ _).symm
    simp_rw [hh]
    rw [lamps_at,planting,end_value]

theorem planting_ok (i : Fin q) (z : Bool) (P : Ed → Prop)
    (hp : ∀ r, (∑ e, mark (r ∈ ends e ∧ P e)) ≤ 1) : feasible a (planting a i z P) := by
  rintro (s | (p | t))
  · rw [site_load]
    rcases s with l | (eqn | x)
    · exact mark_le _
    · exact mark_le _
    · by_cases hf : free a x.1 i
      · simpa only [hf,not_true_eq_false,mark_false,mark_true,zero_mul,one_mul,zero_add] using
          hp x.2
      · simp [hf,mark_le]
  · rw [split_load]
    simp only [nStar,sum_singleton,planting,lightSupp,ep,extra,mem_insert,mem_singleton,
      Sum.inr.injEq,reduceCtorEq,or_self,mark_false,zero_mul,sum_const_zero,add_zero]
    exact (Nat.mul_le_mul (mark_le _) (mark_le _)).trans (by decide)
  · rw [split_load]
    change (∑ n ∈ (∅ : Finset (N d m)), _) + ∑ l,
      mark (extra a t ∈ lightSupp a l) * planting a i z P (.inr l) ≤ 1
    simp only [sum_empty,zero_add,extra_mem,planting]
    apply le_trans _ (show (∑ l : Lamp a, mark (t = l) * 1) = 1 by
      simp only [mul_one,sum_mark_eq]).le
    exact sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (mark_le _)

theorem saturated_site (i : Fin q) (P : Ed → Prop)
    (hp : ∀ r, (∑ e, mark (r ∈ ends e ∧ P e)) = 1) (s : Site d m) :
    load a (planting a i true P) (.inl s) = 1 := by
  rw [site_load]
  rcases s with l | (eqn | x)
  · exact mark_of rfl
  · exact mark_of rfl
  · simp only [hp, mark_true, mul_one]
    exact (add_comm _ _).trans (mark_compl _)

theorem color_from_rows {I : Type} [Fintype I] {b k : ℕ} (h : Fin q → Bool)
    (R : I → Atom a → ℕ) (hb : ∀ i, feasible a (R i))
    (hc : ∀ e, ∑ i, R i e = b * weight a h e) (hi : Fintype.card I = k) :
    HasProperEdgeColoring (replicateEdges (system a h) b) k := by
  let g := Fintype.equivFinOfCardEq hi
  let C := fun e => (univ.filter (fun i => R i e = 1)).map g.toEmbedding
  have le (i : I) (e : Atom a) : R i e ≤ 1 := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (support a e).card by rw [support_card]; decide)
    have ht := one_term (fun f => mark (v ∈ support a f) * R i f) e
    rw [mark_of hv,one_mul] at ht
    exact ht.trans (hb i v)
  apply (block_colors (support_card a) (weight a h) b k).mpr
  refine ⟨C,?_,?_⟩
  · intro e
    unfold C
    rw [card_map,← mark_sum,← hc]
    refine sum_congr rfl fun i _ => ?_
    by_cases hr : R i e = 1
    · rw [mark_of hr,hr]
    · rw [mark_not hr]; have := le i e; omega
  · intro e f hn v he hf
    refine disjoint_left.mpr fun {c} h₁ h₂ => ?_
    obtain ⟨i,hi',rfl⟩ := mem_map.mp h₁
    obtain ⟨j,hj,hji⟩ := mem_map.mp h₂
    have hj' := g.injective hji
    subst j
    let U := fun x => mark (v ∈ support a x) * R i x
    have ht := sum_le_sum_of_subset_of_nonneg
      (subset_univ ({e,f} : Finset (Atom a))) (fun x _ _ => Nat.zero_le (U x))
    have h := ht.trans (hb i v)
    rw [sum_pair hn] at h
    simp [U,he,hf,(mem_filter.mp hi').2,(mem_filter.mp hj).2] at h

omit [NeZero d] in
theorem port_card (d m : ℕ) :
    Fintype.card (Port d m) = (30 * d + 10) * count d m := by
  simp only [Port,Test,Stage,End,Role,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,words_card]
  ring

omit [NeZero d] in
theorem site_card (d m : ℕ) :
    Fintype.card (Site d m) = (1510 * d + 510) * count d m := by
  have hL : Fintype.card (L d m) = 50 * Fintype.card (Port d m) := by
    rw [show Fintype.card (L d m) =
        @Fintype.card (((Port d m × Fin 17) ⊕ (Port d m × Fin 17)) ⊕ (Fin 16 × Port d m))
          (@instFintypeSum _ _
            (@instFintypeSum _ _ (instFintypeProd (Port d m) (Fin 17)) (instFintypeProd (Port d m) (Fin 17)))
            (instFintypeProd (Fin 16) (Port d m))) from rfl]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  change Fintype.card (L d m ⊕ (Eqn d m ⊕ End d m)) = _
  rw [Fintype.card_sum, hL, port_card, Fintype.card_sum]
  simp only [Eqn, Test, Stage, End, Role, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, words_card]
  ring

end KahnDisproof.Digit
