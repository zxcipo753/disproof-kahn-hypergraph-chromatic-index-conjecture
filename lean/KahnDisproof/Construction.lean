module

public import KahnDisproof.Rows

@[expose] public section

/-!
The same graph constructor handles every set of retained nodes.
A heavy label is a pair consisting of a selecting coordinate and
one of three indices. The two cycle links distinguish nodes. The
incidence formula then converts sums over labeled jobs to local loads.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Gadget

open Ports Tests Petersen

abbrev Site (q : ℕ) := L q ⊕ (Eqn q ⊕ Endpoint q)
abbrev KahnVert (q : ℕ) := Site q ⊕ (Port q ⊕ Light q)
abbrev Keep (q : ℕ) := N q → Bool

variable {q : ℕ}

def anc (p : Port q) (t : Fin 17) : KahnVert q := .inl (.inl (.inl (.inl (p,t))))
def bend (p : Port q) (t : Fin 17) : KahnVert q := .inl (.inl (.inl (.inr (p,t))))
def arc (s : Fin 16) (p : Port q) : KahnVert q := .inl (.inl (.inr (s,p)))
def eqPt (e : Eqn q) : KahnVert q := .inl (.inr (.inl e))
def ep (x : Endpoint q) : KahnVert q := .inl (.inr (.inr x))
def spare (p : Port q) : KahnVert q := .inr (.inl p)
def extra (l : Light q) : KahnVert q := .inr (.inr l)
def endPort (x : Endpoint q) : Port q := (x.1,.inr x.2)
def outlet : Port q → KahnVert q
  | (w,.inl j) => eqPt (w,rowOf j)
  | (w,.inr r) => ep (w,r)

def third (p : Port q) (b : Bool) : Fin 17 → KahnVert q :=
  Fin.cases (if b = polarity p then outlet p else spare p)
    (fun s => arc s (if b then p else (wire name s).symm p))

def nodeSupp (n : N q) : Finset (KahnVert q) :=
  {anc n.1 n.2.1, bend n.1 (if n.2.2 then prev n.2.1 else n.2.1),
    third n.1 n.2.2 n.2.1}

def lightSupp (l : Light q) : Finset (KahnVert q) := {ep (lo l), ep (hi l), extra l}

theorem light_size (l : Light q) : (lightSupp l).card = 3 := by
  simp [lightSupp, ep, extra, lo_ne_hi]

def nStar : KahnVert q → Finset (N q)
  | .inl (.inl l) => {left l, right (wire name) l}
  | .inl (.inr (.inl (w,r))) => row w r
  | .inl (.inr (.inr x)) => {readNode (endPort x)}
  | .inr (.inl p) => {(p,0,!(polarity p))}
  | .inr (.inr _) => ∅

theorem star_bound (v : KahnVert q) : (nStar v).card ≤ 4 := by
  rcases v with ((l | (⟨w,r⟩ | x)) | (p | t))
  · simp [nStar, lr_ne]
  · exact card_image_le.trans (slots_bound r)
  · simp [nStar]
  · simp [nStar]
  · simp [nStar]

theorem at_row (n : N q) (w : Word q) (r : Fin 5) :
    n ∈ row w r ↔ ∃ j, rowOf j = r ∧ readNode (w,.inl j) = n := by
  simp only [row, mem_image, slots_mem]

theorem outlet_row (p : Port q) (b : Bool) (w : Word q) (r : Fin 5) :
    (p,0,b) ∈ row w r ↔ eqPt (w,r) = outlet p ∧ b = polarity p := by
  rw [at_row]
  constructor
  · rintro ⟨j,hj,h⟩
    have hp : (w,Sum.inl j) = p := congrArg Prod.fst h
    have hb : polarity (w,Sum.inl j) = b := congrArg (fun n : N q => n.2.2) h
    rw [← hp, ← hb, ← hj]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,hb⟩
    subst b
    rcases p with ⟨y,j | j⟩
    · simp only [outlet, eqPt, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨j,rfl,rfl⟩
    · simp [outlet, eqPt, ep] at h

theorem outlet_end (p : Port q) (b : Bool) (x : Endpoint q) :
    (p,0,b) = readNode (endPort x) ↔ ep x = outlet p ∧ b = polarity p := by
  rcases x with ⟨w,r⟩
  rcases p with ⟨y,j | j⟩
  · simp [readNode, endPort, outlet, eqPt, ep]
  · simp [readNode, endPort, outlet, ep]; grind

theorem third_zero (p : Port q) (b : Bool) (v : KahnVert q)
    (hv : ∀ l : L q, v ≠ .inl (.inl l)) :
    v = third p b 0 ↔ (p,0,b) ∈ nStar v := by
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
  · have h : spare p' ≠ outlet p := by
      rcases p with ⟨y,j | j⟩
      · simp [spare, outlet, eqPt]
      · simp [spare, outlet, ep]
    change spare p' = _ ↔ (p,0,b) ∈ ({(p',0,!(polarity p'))} : Finset (N q))
    split <;> simp only [h, mem_singleton, Prod.mk.injEq]
    · grind
    · rename_i hne
      simp only [spare, Sum.inr.injEq, Sum.inl.injEq, true_and]
      constructor
      · rintro rfl; exact ⟨rfl, by cases b <;> cases hpol : polarity p' <;> simp_all⟩
      · rintro ⟨rfl, _⟩; rfl
  · rcases p with ⟨y,j | j⟩
    · by_cases h : b = polarity (y,.inl j) <;> simp [h, nStar, outlet, eqPt, spare]
    · by_cases h : b = polarity (y,.inr j) <;> simp [h, nStar, outlet, ep, spare]

theorem third_not_cycle (p : Port q) (b : Bool) (t : Fin 17)
    (u : (Port q × Fin 17) ⊕ (Port q × Fin 17)) :
    (Sum.inl (.inl (.inl u)) : KahnVert q) ≠ third p b t := by
  cases t using Fin.cases with
  | zero =>
    simp only [third, Fin.cases_zero]
    split
    · rcases p with ⟨w,j | j⟩
      · simp [outlet, eqPt]
      · simp [outlet, ep]
    · simp [spare]
  | succ => simp [third, arc]

theorem node_size (n : N q) : (nodeSupp n).card = 3 := by
  rcases n with ⟨p,t,b⟩
  have ha : anc p t ≠ third p b t := third_not_cycle p b t (.inl (p,t))
  have hb (s : Fin 17) : bend p s ≠ third p b t := third_not_cycle p b t (.inr (p,s))
  have hab (s : Fin 17) : anc p t ≠ bend p s := by simp [anc, bend]
  simp [nodeSupp, hab, ha, hb]

theorem third_arc (p : Port q) (b : Bool) (t : Fin 17) (s : Fin 16) (z : Port q) :
    arc s z = third p b t ↔ (p,t,b) ∈ nStar (arc s z) := by
  cases t using Fin.cases with
  | zero =>
    simp only [third, Fin.cases_zero]
    split
    · rcases p with ⟨w,j | j⟩
      · simp [outlet, eqPt, arc, nStar, left, right, (Fin.succ_ne_zero s).symm]
      · simp [outlet, ep, arc, nStar, left, right, (Fin.succ_ne_zero s).symm]
    · simp [spare, arc, nStar, left, right, (Fin.succ_ne_zero s).symm]
  | succ u =>
    cases b
    · simp [arc, third, nStar, left, right, Equiv.eq_symm_apply]; grind
    · simp [arc, third, nStar, left, right]; grind

theorem node_mem (v : KahnVert q) (n : N q) : v ∈ nodeSupp n ↔ n ∈ nStar v := by
  rcases n with ⟨p,t,b⟩
  simp only [nodeSupp, mem_insert, mem_singleton]
  by_cases h : ∃ l : L q, v = .inl (.inl l)
  · obtain ⟨(u | ⟨s,z⟩),rfl⟩ := h
    · rcases u with ⟨z,i⟩ | ⟨z,i⟩
      · rw [or_iff_left (third_not_cycle p b t (.inl (z,i)))]
        cases b <;> simp [anc, bend, nStar, left, right] <;> grind
      · rw [or_iff_left (third_not_cycle p b t (.inr (z,i)))]
        have ht : i = prev t ↔ advance i = t := by
          constructor
          · rintro rfl; exact next_prev _
          · rintro rfl; exact (prev_next _).symm
        cases b <;> simp [anc, bend, nStar, left, right] <;> grind
    · rw [show (Sum.inl (.inl (.inr (s,z))) : KahnVert q) = arc s z from rfl,
        third_arc]; simp [arc, anc, bend]
  · push Not at h
    have ha : v ≠ anc p t := h (.inl (.inl (p,t)))
    have hb : v ≠ bend p (if b then prev t else t) := h (.inl (.inr (p,_)))
    rw [or_iff_right ha, or_iff_right hb]
    cases t using Fin.cases with
    | zero => exact third_zero p b v h
    | succ s =>
      have hn : v ≠ third p b s.succ := by
        simp only [third, Fin.cases_succ, arc]
        exact h _
      rw [iff_false_intro hn, false_iff]
      rcases v with ((l | (⟨w,r⟩ | x)) | (z | l))
      · exact (h l rfl).elim
      · simp [nStar, at_row, readNode, (Fin.succ_ne_zero s).symm]
      · simp [nStar, readNode]
      · simp [nStar]
      · simp [nStar]

/-- Two cycle links recover the port, index and sign, even on a loop
of one of the sixteen permutations. -/
theorem node_injective (q : ℕ) : Function.Injective (nodeSupp (q := q)) := by
  rintro ⟨p,t,b⟩ ⟨z,u,c⟩ h
  have ha : anc p t ∈ nodeSupp (z,u,c) := by
    rw [← h]
    exact mem_insert_self ..
  have hb : bend p (if b then prev t else t) ∈ nodeSupp (z,u,c) := by
    rw [← h]
    exact mem_insert_of_mem (mem_insert_self ..)
  simp only [nodeSupp, mem_insert, mem_singleton, anc, bend, third_not_cycle] at ha hb
  have he : p = z ∧ t = u := by simpa using ha
  obtain ⟨hp, hu⟩ := he
  subst z
  subst u
  have ht : prev t ≠ t := (show ∀ i, prev i ≠ i by decide) t
  cases b <;> cases c <;> simp at hb ⊢ <;> grind

theorem ep_mem (x : Endpoint q) (l : Light q) : ep x ∈ lightSupp l ↔ touch x l := by
  simp [ep, lightSupp, extra, touch]

theorem extra_mem (x l : Light q) : extra x ∈ lightSupp l ↔ x = l := by
  simp [ep, lightSupp, extra]

theorem extra_not_node (l : Light q) (n : N q) : extra l ∉ nodeSupp n := by
  rw [node_mem]; simp [extra, nStar]

abbrev Labels (k : Keep q) (n : N q) :=
  {i : Fin q // i ∈ selected n ∧ k n = true} × Fin 3
abbrev Heavy (k : Keep q) := Σ n, Labels k n
abbrev Job (k : Keep q) := Heavy k ⊕ Light q

def full (q : ℕ) : Keep q := fun _ => true
abbrev KahnJob (q : ℕ) := Job (full q)

def graph (k : Keep q) : MultiHypergraph (KahnVert q) (Job k) :=
  ⟨Sum.elim (fun h => nodeSupp h.1) lightSupp⟩

def kahnHypergraph (q : ℕ) (_hq : 2 ≤ q) : MultiHypergraph (KahnVert q) (KahnJob q) :=
  graph (full q)

theorem uniform (k : Keep q) : IsUniform (graph k) 3 := by
  rintro (h | l)
  · exact node_size h.1
  · exact light_size l

theorem group_size (k : Keep q) (n : N q) :
    Fintype.card (Labels k n) = if k n then 3 * (selected n).card else 0 := by
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fin]
  by_cases he : k n = true
  · rw [ite_eq_left he]
    have hh : univ.filter (fun i => i ∈ selected n ∧ k n = true) = selected n := by
      ext; simp [he]
    rw [hh, mul_comm]
  · simp [he]

theorem site_card (q : ℕ) : Fintype.card (Site q) = 1265 * 4 ^ q := by
  simp only [Site, L, Link, Port, Slot, Eqn, Endpoint, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, word_card]
  ring

/-- Counts on supports for a predicate on the labeled jobs. -/
def bits (k : Keep q) (p : Job k → Prop) (n : N q) :=
  ∑ g : Labels k n, mark (p (.inl ⟨n,g⟩))

def lamps (k : Keep q) (p : Job k → Prop) (l : Light q) := mark (p (.inr l))

def load (b : N q → ℕ) (d : Light q → ℕ) (v : KahnVert q) :=
  (∑ n ∈ nStar v, b n) + ∑ l, mark (v ∈ lightSupp l) * d l

theorem load_eq (k : Keep q) (p : Job k → Prop) (v : KahnVert q) :
    ∑ e, mark (v ∈ (graph k).support e ∧ p e) = load (bits k p) (lamps k p) v := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, load, ← sum_on (nStar v) (bits k p)]
  change (∑ n, ∑ g : Labels k n, mark (v ∈ nodeSupp n ∧ p (.inl ⟨n,g⟩))) +
      (∑ l, mark (v ∈ lightSupp l ∧ p (.inr l))) = _
  simp only [mark_and, node_mem, bits, lamps, ← mul_sum]

theorem link_load (b : N q → ℕ) (d : Light q → ℕ) (l : L q) :
    load b d (.inl (.inl l)) = b (left l) + b (right (wire name) l) := by
  simp [load, nStar, lr_ne, lightSupp, extra, ep]

theorem eq_load (b : N q → ℕ) (d : Light q → ℕ) (w : Word q) (r : Fin 5) :
    load b d (eqPt (w,r)) = ∑ n ∈ row w r, b n := by
  simp [load, eqPt, nStar, lightSupp, extra, ep]

theorem ep_load (b : N q → ℕ) (d : Light q → ℕ) (x : Endpoint q) :
    load b d (ep x) = b (readNode (endPort x)) + ∑ l, mark (touch x l) * d l := by
  unfold load
  simp only [ep_mem]
  rw [show nStar (ep x) = {readNode (endPort x)} by rfl, sum_singleton]

theorem group_le (k : Keep q) (n : N q) (e : Job k)
    (he : (graph k).support e = nodeSupp n) :
    Fintype.card (Labels k n) ≤ supportMultiplicity (graph k) e := by
  let f : Labels k n → Job k := fun g => .inl ⟨n,g⟩
  have hf : Function.Injective f := by
    intro g h hgh
    exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj hgh)).2
  rw [← card_univ, ← card_image_of_injective _ hf]
  refine card_le_card fun j hj => ?_
  obtain ⟨g, _, rfl⟩ := mem_image.mp hj
  exact mem_filter.mpr ⟨mem_univ _, he.symm⟩

theorem node_multiplicity (k : Keep q) (h : Heavy k) :
    supportMultiplicity (graph k) (.inl h) = Fintype.card (Labels k h.1) := by
  apply le_antisymm _ (group_le k h.1 (.inl h) rfl)
  rcases h with ⟨n,g⟩
  let f : Labels k n → Job k := fun j => .inl ⟨n,j⟩
  apply le_trans _ (show (univ.image f).card ≤ Fintype.card (Labels k n) by
    rw [← card_univ]; exact card_image_le)
  refine card_le_card fun e he => ?_
  have hs := (mem_filter.mp he).2
  rcases e with ⟨n',j⟩ | l
  · have hn : n' = n := node_injective q hs
    subst n'
    exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  · have hm : extra l ∈ nodeSupp n := by
      change lightSupp l = nodeSupp n at hs
      rw [← hs]
      exact (extra_mem l l).mpr rfl
    exact (extra_not_node l n hm).elim

end KahnDisproof.Gadget
