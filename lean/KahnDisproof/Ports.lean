module

public import KahnDisproof.Escape

@[expose] public section

/-!
Lemma 2.2. A port has two nodes at each index, with true for P and
false for N. The links join equal indices, consecutive indices and
permuted ports. A natural number at a node counts selected labels.
The two endpoint inequalities force these counts to be bits.
The global permutations preserve the fibers of the variable name map.
-/

noncomputable section
open Finset

namespace KahnDisproof.Ports

abbrev Node (P : Type) := P × Fin 17 × Bool
abbrev Link (P : Type) := ((P × Fin 17) ⊕ (P × Fin 17)) ⊕ (Fin 16 × P)

def lit (b sign : Bool) : Bool := if sign then b else !b

def advance (t : Fin 17) : Fin 17 := t + 1
def prev (t : Fin 17) : Fin 17 := t - 1

@[simp] theorem next_prev : ∀ t, advance (prev t) = t := by decide
@[simp] theorem prev_next : ∀ t, prev (advance t) = t := by decide
theorem next_ne : ∀ t, advance t ≠ t := by decide
theorem next_cast : ∀ t : Fin 16, advance t.castSucc = t.succ := by decide

variable {P Z : Type}

def left : Link P → Node P
  | .inl (.inl (p, t)) => (p, t, true)
  | .inl (.inr (p, t)) => (p, advance t, true)
  | .inr (s, p) => (p, s.succ, true)

def right (π : Escape.Tuple P) : Link P → Node P
  | .inl (.inl (p, t)) => (p, t, false)
  | .inl (.inr (p, t)) => (p, t, false)
  | .inr (s, p) => (π s p, s.succ, false)

theorem lr_ne (π : Escape.Tuple P) (l : Link P) : left l ≠ right π l := by
  rcases l with ((⟨p,t⟩ | ⟨p,t⟩) | ⟨s,p⟩) <;> simp [left, right]

def errors (b : Node P → ℕ) (p : P) :=
  (∑ t : Fin 17, (1 - (b (p,t,true) + b (p,t,false)))) +
  (∑ t : Fin 17, (1 - (b (p,advance t,true) + b (p,t,false))))

def sound (b : Node P → ℕ) (p : P) :=
  ∀ t : Fin 17, b (p,t,true) + b (p,t,false) ≤ 1 ∧
    b (p,advance t,true) + b (p,t,false) ≤ 1

def vote (b : Node P → ℕ) (p : P) := decide (b (p,0,true) = 1)

theorem alternate (b : Node P → ℕ) (p : P) (hs : sound b p) (h : errors b p = 0)
    (t : Fin 17) (sign : Bool) :
    b (p,t,sign) = mark (lit (vote b p) sign = true) := by
  unfold errors at h
  have pair (u : Fin 17) : b (p,u,true) + b (p,u,false) = 1 ∧
      b (p,advance u,true) + b (p,u,false) = 1 := by
    have h₁ := sum_zero_at ((zeros h).1) u
    have h₂ := sum_zero_at ((zeros h).2) u
    have := hs u
    omega
  have same (u : Fin 17) : b (p,u,true) = b (p,0,true) := by
    induction u using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hi := pair i.castSucc
      rw [next_cast] at hi
      omega
  have h₀ := pair 0
  have ht := pair t
  have he := same t
  by_cases hb : b (p,0,true) = 1 <;> cases sign <;> simp [lit, vote, hb] <;> omega

section Majority
variable [Fintype P] [DecidableEq P]

theorem majority (π : Escape.Tuple P)
    (hex : ∀ U : Finset P, 1 ≤ U.card → 2 * U.card ≤ Fintype.card P →
      U.card ≤ Escape.exits U π) (v : P → Bool) (a : P → ℕ) (d : Fin 16 → P → ℕ)
    (hd : ∀ s p, v p ≠ v (π s p) → 1 ≤ a p + a (π s p) + d s p) :
    ∃ z : Bool, (∑ p, mark (v p ≠ z)) ≤ 32 * (∑ p, a p) + ∑ s, ∑ p, d s p := by
  let U := fun z => univ.filter fun p => v p ≠ z
  have size : (U true).card + (U false).card = Fintype.card P := by
    unfold U
    rw [← mark_sum, ← mark_sum, ← sum_add_distrib]
    have hv (p : P) : mark (v p ≠ true) + mark (v p ≠ false) = 1 := by
      cases v p <;> simp
    simp only [hv, sum_const, card_univ, smul_eq_mul, mul_one]
  obtain ⟨z, hz⟩ : ∃ z, 2 * (U z).card ≤ Fintype.card P := by
    by_cases ht : 2 * (U true).card ≤ Fintype.card P
    · exact ⟨true, ht⟩
    · exact ⟨false, by omega⟩
  refine ⟨z, ?_⟩
  rw [mark_sum]
  change (U z).card ≤ _
  by_cases h : 1 ≤ (U z).card
  · apply (hex _ h hz).trans
    have arc (s : Fin 16) :
        ((U z).filter (fun p => π s p ∉ U z)).card ≤
          2 * (∑ p, a p) + ∑ p, d s p := by
      calc
        _ = ∑ p, mark (p ∈ U z ∧ π s p ∉ U z) := by
          rw [mark_sum]; congr 1; ext; simp
        _ ≤ ∑ p, (a p + a (π s p) + d s p) := by
          refine sum_le_sum fun p _ => ?_
          by_cases he : v p = v (π s p)
          · rw [mark_not (show ¬ (p ∈ U z ∧ π s p ∉ U z) by simp [U, he])]
            exact Nat.zero_le _
          · exact (mark_le _).trans (hd s p he)
        _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp (π s) a, two_mul]
    unfold Escape.exits
    apply (sum_le_sum (s := univ) fun s _ => arc s).trans
    rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
    omega
  · omega

theorem local_decode (π : Escape.Tuple P)
    (hex : ∀ U : Finset P, 1 ≤ U.card → 2 * U.card ≤ Fintype.card P →
      U.card ≤ Escape.exits U π) (b : Node P → ℕ) (hs : ∀ p, sound b p)
    (hc : ∀ (s : Fin 16) p, b (p,s.succ,true) + b (π s p,s.succ,false) ≤ 1)
    (sign : P → Bool) :
    ∃ z : Bool,
      (∑ p, mark (b (p,0,sign p) ≠ mark (lit z (sign p) = true))) ≤
        33 * (∑ p, errors b p) +
          ∑ s : Fin 16, ∑ p, (1 - (b (p,s.succ,true) + b (π s p,s.succ,false))) := by
  let d := fun (s : Fin 16) p => 1 - (b (p,s.succ,true) + b (π s p,s.succ,false))
  have hd (s : Fin 16) (p : P) (hv : vote b p ≠ vote b (π s p)) :
      1 ≤ errors b p + errors b (π s p) + d s p := by
    by_cases h₁ : errors b p = 0
    · by_cases h₂ : errors b (π s p) = 0
      · have hp := alternate b p (hs p) h₁ s.succ true
        have hq := alternate b _ (hs _) h₂ s.succ false
        have hh := hc s p
        unfold d
        cases he : vote b p <;> cases hf : vote b (π s p) <;>
          simp [lit, he, hf] at hv hp hq <;> omega
      · omega
    · omega
  obtain ⟨z, hz⟩ := majority π hex (vote b) (errors b) d hd
  refine ⟨z, ?_⟩
  calc
    _ ≤ ∑ p, (mark (vote b p ≠ z) + errors b p) := by
      refine sum_le_sum fun p _ => ?_
      by_cases he : vote b p = z ∧ errors b p = 0
      · rw [alternate b p (hs p) he.2, he.1]; simp
      · apply (mark_le _).trans
        by_cases hv : vote b p = z
        · have : errors b p ≠ 0 := fun ha => he ⟨hv, ha⟩
          omega
        · rw [mark_of hv]; omega
    _ ≤ _ := by rw [sum_add_distrib]; unfold d at hz; omega

end Majority

abbrev Fiber (g : P → Z) (z : Z) := {p : P // g p = z}

def lift (g : P → Z) (f : ∀ z, Fiber g z → Fiber g z) (p : P) : P :=
  (f (g p) ⟨p, rfl⟩).val

theorem lift_apply (g : P → Z) (f : ∀ z, Fiber g z → Fiber g z) (z : Z)
    (p : Fiber g z) : lift g f p.val = (f z p).val := by
  rcases p with ⟨p, rfl⟩
  rfl

variable [Fintype P] [DecidableEq P] [DecidableEq Z]

def localPerm (g : P → Z) (z : Z) := (Escape.exists_tuple (Fiber g z)).choose

def wire (g : P → Z) : Escape.Tuple P := fun s =>
  { toFun := lift g (fun z => localPerm g z s)
    invFun := lift g (fun z => (localPerm g z s).symm)
    left_inv := fun p => by
      unfold lift
      exact (lift_apply g (fun z => (localPerm g z s).symm) (g p)
        (localPerm g (g p) s ⟨p,rfl⟩)).trans (by simp)
    right_inv := fun p => by
      exact (lift_apply g (fun z => localPerm g z s) (g p)
        ((localPerm g (g p) s).symm ⟨p,rfl⟩)).trans (by simp) }

theorem wire_name (g : P → Z) (s : Fin 16) (p : P) : g (wire g s p) = g p :=
  (localPerm g (g p) s ⟨p,rfl⟩).property

omit [DecidableEq P] in
theorem fiber_sum [Fintype Z] (g : P → Z) (f : P → ℕ) :
    ∑ z, ∑ p : Fiber g z, f p.val = ∑ p, f p := by
  rw [← sum_partition g f]
  refine sum_congr rfl fun z _ => ?_
  exact sum_bij (fun (p : Fiber g z) _ => p.val) (fun p _ => mem_filter.mpr ⟨mem_univ _, p.property⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun p h => ⟨⟨p, (mem_filter.mp h).2⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)

def gap (g : P → Z) (b : Node P → ℕ) (l : Link P) :=
  1 - (b (left l) + b (right (wire g) l))

/-- One occurrence at each port. Deleted nodes simply have value zero. -/
theorem decode [Fintype Z] (g : P → Z) (b : Node P → ℕ)
    (hb : ∀ l, b (left l) + b (right (wire g) l) ≤ 1) (sign : P → Bool) :
    ∃ val : Z → Bool,
      (∑ p, mark (b (p,0,sign p) ≠ mark (lit (val (g p)) (sign p) = true))) ≤
        33 * ∑ l, gap g b l := by
  let err := fun p z => mark (b (p,0,sign p) ≠ mark (lit z (sign p) = true))
  let d := fun p => ∑ s : Fin 16, gap g b (.inr (s,p))
  have one (z : Z) : ∃ v, (∑ p : Fiber g z, err p.val v) ≤
      33 * (∑ p : Fiber g z, errors b p.val) + ∑ p : Fiber g z, d p.val := by
    let c : Node (Fiber g z) → ℕ := fun n => b (n.1.val,n.2)
    have hw (s : Fin 16) (p : Fiber g z) :
        wire g s p.val = (localPerm g z s p).val :=
      lift_apply g (fun w => localPerm g w s) z p
    have hs (p : Fiber g z) : sound c p := fun t =>
      ⟨hb (.inl (.inl (p.val,t))), hb (.inl (.inr (p.val,t)))⟩
    have hc (s : Fin 16) (p : Fiber g z) :
        c (p,s.succ,true) + c (localPerm g z s p,s.succ,false) ≤ 1 := by
      have hh := hb (.inr (s,p.val))
      simp only [left, right, hw] at hh
      exact hh
    obtain ⟨v, hv⟩ := local_decode (localPerm g z) (Escape.exists_tuple _).choose_spec
      c hs hc (fun p => sign p.val)
    refine ⟨v, ?_⟩
    unfold d
    rw [sum_comm]
    simp only [gap, left, right, hw]
    exact hv
  choose val hv using one
  refine ⟨val, ?_⟩
  have ht := sum_le_sum (s := univ) fun z _ => hv z
  rw [sum_add_distrib, ← mul_sum, fiber_sum g (errors b), fiber_sum g d] at ht
  change (∑ p, err p (val (g p))) ≤ _
  rw [← fiber_sum g (fun p => err p (val (g p)))]
  have he : (∑ z, ∑ p : Fiber g z, err p.val (val (g p.val))) =
      ∑ z, ∑ p : Fiber g z, err p.val (val z) := by
    exact sum_congr rfl fun _ _ => sum_congr rfl fun p _ => by rw [p.property]
  rw [he]
  apply ht.trans
  have htotal : ∑ l, gap g b l = (∑ p, errors b p) + ∑ p, d p := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, errors, sum_add_distrib, d]
    have swap : (∑ s : Fin 16, ∑ p : P, gap g b (.inr (s,p))) =
        (∑ p : P, ∑ s : Fin 16, gap g b (.inr (s,p))) := sum_comm
    rw [swap]; rfl
  rw [htotal]
  omega

end KahnDisproof.Ports
