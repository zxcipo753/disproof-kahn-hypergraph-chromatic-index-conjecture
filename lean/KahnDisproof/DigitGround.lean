module

public import KahnDisproof.DigitRows
public import KahnDisproof.Transfer

@[expose] public section

/-!
The assignment of the two cycle points and the third point follows the
single-word construction, with a sum type for test and endpoint ports.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Digit
open Ports Tests Petersen
open Gadget (rowOf slots_mem slots_bound)

abbrev L (d m : ℕ) := Link (Port d m)
abbrev Site (d m : ℕ) := L d m ⊕ (Eqn d m ⊕ End d m)

noncomputable instance instFintypeL (d m : ℕ) : Fintype (L d m) :=
  letI : Fintype (Port d m) := inferInstance
  @instFintypeSum _ _
    (@instFintypeSum _ _ (instFintypeProd (Port d m) (Fin 17)) (instFintypeProd (Port d m) (Fin 17)))
    (instFintypeProd (Fin 16) (Port d m))

variable {q d m : ℕ} (a : Addr q d m) [NeZero d]
abbrev Vert := Site d m ⊕ (Port d m ⊕ Lamp a)

def anc (p : Port d m) (t : Fin 17) : Vert a := .inl (.inl (.inl (.inl (p,t))))
def bend (p : Port d m) (t : Fin 17) : Vert a := .inl (.inl (.inl (.inr (p,t))))
def arc (s : Fin 16) (p : Port d m) : Vert a := .inl (.inl (.inr (s,p)))
def eqPt (e : Eqn d m) : Vert a := .inl (.inr (.inl e))
def ep (x : End d m) : Vert a := .inl (.inr (.inr x))
def spare (p : Port d m) : Vert a := .inr (.inl p)
def extra (l : Lamp a) : Vert a := .inr (.inr l)
def endPort (x : End d m) : Port d m := .inr x
def outlet : Port d m → Vert a
  | .inl (w,j) => eqPt a (w,rowOf j)
  | .inr x => ep a x

def third (p : Port d m) (b : Bool) : Fin 17 → Vert a :=
  Fin.cases (if b = polarity p then outlet a p else spare a p)
    (fun s => arc a s (if b then p else (wire name s).symm p))

def nodeSupp (n : N d m) : Finset (Vert a) :=
  {anc a n.1 n.2.1, bend a n.1 (if n.2.2 then prev n.2.1 else n.2.1),
    third a n.1 n.2.2 n.2.1}

def lightSupp (l : Lamp a) : Finset (Vert a) := {ep a (low a l), ep a (high a l), extra a l}

omit [NeZero d] in
theorem light_size (l : Lamp a) : (lightSupp a l).card = 3 := by
  simp [lightSupp, ep, extra, separate]

def nStar : Vert a → Finset (N d m)
  | .inl (.inl l) => {left l, right (wire name) l}
  | .inl (.inr (.inl (w,r))) => row w r
  | .inl (.inr (.inr x)) => {readNode (endPort x)}
  | .inr (.inl p) => {(p,0,!(polarity p))}
  | .inr (.inr _) => ∅

theorem star_bound (v : Vert a) : (nStar a v).card ≤ 4 := by
  rcases v with ((l | (⟨w,r⟩ | x)) | (p | t))
  · simp [nStar, lr_ne]
  · exact card_image_le.trans (slots_bound r)
  · simp [nStar]
  · simp [nStar]
  · simp [nStar]

omit [NeZero d] in
theorem at_row (n : N d m) (w : Test d m) (r : Fin 5) :
    n ∈ row w r ↔ ∃ j, rowOf j = r ∧ readNode (.inl (w,j)) = n := by
  simp only [row, mem_image, slots_mem]

omit [NeZero d] in
theorem outlet_row (p : Port d m) (b : Bool) (w : Test d m) (r : Fin 5) :
    (p,0,b) ∈ row w r ↔ eqPt a (w,r) = outlet a p ∧ b = polarity p := by
  rw [at_row]
  constructor
  · rintro ⟨j,hj,h⟩
    have hp : (Sum.inl (w,j)) = p := congrArg Prod.fst h
    have hb : polarity (Sum.inl (w,j)) = b := congrArg (fun n : N d m => n.2.2) h
    rw [← hp, ← hb, ← hj]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,hb⟩
    subst b
    rcases p with ⟨y,j⟩ | ⟨y,j⟩
    · simp only [outlet, eqPt, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨j,rfl,rfl⟩
    · simp [outlet, eqPt, ep] at h

omit [NeZero d] in
theorem outlet_end (p : Port d m) (b : Bool) (x : End d m) :
    (p,0,b) = readNode (endPort x) ↔ ep a x = outlet a p ∧ b = polarity p := by
  rcases x with ⟨w,r⟩
  rcases p with ⟨y,j⟩ | ⟨y,j⟩
  · simp [readNode, endPort, outlet, eqPt, ep]
  · simp [readNode, endPort, outlet, ep]; grind

theorem third_zero (p : Port d m) (b : Bool) (v : Vert a)
    (hv : ∀ l : L d m, v ≠ .inl (.inl l)) :
    v = third a p b 0 ↔ (p,0,b) ∈ nStar a v := by
  simp only [third, Fin.cases_zero]
  rcases v with ((l | (⟨w,r⟩ | x)) | (p' | t))
  · exact (hv l rfl).elim
  · rw [nStar, outlet_row]
    split
    · exact (and_iff_left (by assumption)).symm
    · rename_i h; simp [spare, h]
  · rw [nStar, mem_singleton, outlet_end]
    split
    · exact (and_iff_left (by assumption)).symm
    · rename_i h; simp [spare, h]
  · have h : spare a p' ≠ outlet a p := by
      rcases p with ⟨y,j⟩ | ⟨y,j⟩
      · simp [spare, outlet, eqPt]
      · simp [spare, outlet, ep]
    change spare a p' = _ ↔ (p,0,b) ∈ ({(p',0,!(polarity p'))} : Finset (N d m))
    split <;> simp only [h, mem_singleton, Prod.mk.injEq]
    · grind
    · rename_i hne
      simp only [spare, Sum.inr.injEq, Sum.inl.injEq, true_and]
      constructor
      · rintro rfl; exact ⟨rfl, by cases b <;> cases hpol : polarity p' <;> simp_all⟩
      · rintro ⟨rfl, _⟩; rfl
  · rcases p with ⟨y,j⟩ | ⟨y,j⟩
    · by_cases h : b = polarity (.inl (y,j)) <;> simp [h, nStar, outlet, eqPt, spare]
    · by_cases h : b = polarity (.inr (y,j)) <;> simp [h, nStar, outlet, ep, spare]

theorem third_not_cycle (p : Port d m) (b : Bool) (t : Fin 17)
    (u : (Port d m × Fin 17) ⊕ (Port d m × Fin 17)) :
    (Sum.inl (.inl (.inl u)) : Vert a) ≠ third a p b t := by
  cases t using Fin.cases with
  | zero =>
    simp only [third, Fin.cases_zero]
    split
    · rcases p with ⟨w,j⟩ | ⟨w,j⟩
      · simp [outlet, eqPt]
      · simp [outlet, ep]
    · simp [spare]
  | succ => simp [third, arc]

theorem node_size (n : N d m) : (nodeSupp a n).card = 3 := by
  rcases n with ⟨p,t,b⟩
  have ha : anc a p t ≠ third a p b t := third_not_cycle a p b t (.inl (p,t))
  have hb (s : Fin 17) : bend a p s ≠ third a p b t := third_not_cycle a p b t (.inr (p,s))
  have hab (s : Fin 17) : anc a p t ≠ bend a p s := by simp [anc, bend]
  simp [nodeSupp, hab, ha, hb]

theorem third_arc (p : Port d m) (b : Bool) (t : Fin 17) (s : Fin 16) (z : Port d m) :
    arc a s z = third a p b t ↔ (p,t,b) ∈ nStar a (arc a s z) := by
  cases t using Fin.cases with
  | zero =>
    simp only [third, Fin.cases_zero]
    split
    · rcases p with ⟨w,j⟩ | ⟨w,j⟩
      · simp [outlet, eqPt, arc, nStar, left, right, Ne.symm (Fin.succ_ne_zero s)]
      · simp [outlet, ep, arc, nStar, left, right, Ne.symm (Fin.succ_ne_zero s)]
    · simp [spare, arc, nStar, left, right, Ne.symm (Fin.succ_ne_zero s)]
  | succ u =>
    cases b
    · simp [arc, third, nStar, left, right, Equiv.eq_symm_apply]; grind
    · simp [arc, third, nStar, left, right]; grind

theorem node_mem (v : Vert a) (n : N d m) : v ∈ nodeSupp a n ↔ n ∈ nStar a v := by
  rcases n with ⟨p,t,b⟩
  simp only [nodeSupp, mem_insert, mem_singleton]
  by_cases h : ∃ l : L d m, v = .inl (.inl l)
  · obtain ⟨(u | ⟨s,z⟩),rfl⟩ := h
    · rcases u with ⟨z,i⟩ | ⟨z,i⟩
      · rw [or_iff_left (third_not_cycle a p b t (.inl (z,i)))]
        cases b <;> simp [anc, bend, nStar, left, right] <;> grind
      · rw [or_iff_left (third_not_cycle a p b t (.inr (z,i)))]
        have ht : i = prev t ↔ advance i = t := by
          constructor
          · rintro rfl; exact next_prev _
          · rintro rfl; exact (prev_next _).symm
        cases b <;> simp [anc, bend, nStar, left, right] <;> grind
    · rw [show (Sum.inl (.inl (.inr (s,z))) : Vert a) = arc a s z from rfl,
        third_arc]; simp [arc, anc, bend]
  · push Not at h
    have ha : v ≠ anc a p t := h (.inl (.inl (p,t)))
    have hb : v ≠ bend a p (if b then prev t else t) := h (.inl (.inr (p,_)))
    rw [or_iff_right ha, or_iff_right hb]
    cases t using Fin.cases with
    | zero => exact third_zero a p b v h
    | succ s =>
      have hn : v ≠ third a p b s.succ := by
        simp only [third, Fin.cases_succ, arc]
        exact h _
      rw [iff_false_intro hn, false_iff]
      rcases v with ((l | (⟨w,r⟩ | x)) | (z | l))
      · exact (h l rfl).elim
      · simp [nStar, at_row, readNode, Ne.symm (Fin.succ_ne_zero s)]
      · simp [nStar, readNode]
      · simp [nStar]
      · simp [nStar]

/-- Two cycle links recover the port, index and sign, even on a loop
of one of the sixteen permutations. -/
theorem node_injective : Function.Injective (nodeSupp a) := by
  rintro ⟨p,t,b⟩ ⟨z,u,c⟩ h
  have ha : anc a p t ∈ nodeSupp a (z,u,c) := by
    rw [← h]
    exact mem_insert_self ..
  have hb : bend a p (if b then prev t else t) ∈ nodeSupp a (z,u,c) := by
    rw [← h]
    exact mem_insert_of_mem (mem_insert_self ..)
  simp only [nodeSupp, mem_insert, mem_singleton, anc, bend, third_not_cycle] at ha hb
  have he : p = z ∧ t = u := by simpa using ha
  obtain ⟨hp, hu⟩ := he
  subst z
  subst u
  have ht : prev t ≠ t := (show ∀ i, prev i ≠ i by decide) t
  cases b <;> cases c <;> simp at hb ⊢ <;> grind

omit [NeZero d] in
theorem ep_mem (x : End d m) (l : Lamp a) : ep a x ∈ lightSupp a l ↔ hits a x l := by
  simp [ep, lightSupp, extra, hits]

omit [NeZero d] in
theorem extra_mem (x l : Lamp a) : extra a x ∈ lightSupp a l ↔ x = l := by
  simp [ep, lightSupp, extra]

theorem extra_not_node (l : Lamp a) (n : N d m) : extra a l ∉ nodeSupp a n := by
  rw [node_mem]; simp [extra, nStar]

end KahnDisproof.Digit
