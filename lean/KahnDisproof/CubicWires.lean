module

public import KahnDisproof.SharpPorts

@[expose] public section

/-!
One matching identifies the two shores. In each of the other matchings
one network runs around a cycle while the other uses the sixteen wires
and swaps its index-zero node with the test node.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Cubic

open Ports

abbrev Pos := Option (Bool × Fin 17)
abbrev X (n : ℕ) := Fin n × Pos
abbrev Slot := Option Bool
abbrev Vtx (n : ℕ) := Fin 2 × Fin (35*n)
abbrev Net (n : ℕ) := Escape.Tuple (Fin n)

def shift (s : Fin 16) := s + 8

theorem shift_twice : ∀ s, shift (shift s) = s := by decide
theorem shift_ne : ∀ s, (shift s).succ ≠ s.succ := by decide
theorem shift_ne' : ∀ s, shift s ≠ s := by decide
theorem shift_prev : ∀ s, (shift s).succ ≠ prev s.succ := by decide
theorem prev_ne : ∀ s, prev s ≠ s := by decide

theorem pos_card : Fintype.card Pos = 35 := by
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]

variable {n : ℕ} (π : Net n)

def encode (n : ℕ) : X n ≃ Fin (35*n) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,pos_card,mul_comm])

def wireTo (c : Bool) (j : Fin n) (t : Fin 17) : X n :=
  Fin.cases (motive := fun _ => X n) (j,none) (fun s => (π s j,some (c,(shift s).succ))) t

def wireFrom (c : Bool) (j : Fin n) (t : Fin 17) : X n :=
  Fin.cases (motive := fun _ => X n) (j,none) (fun s => ((π (shift s)).symm j,some (c,(shift s).succ))) t

def go (k : Bool) : X n → X n
  | (j,none) => (j,some (!k,0))
  | (j,some (c,t)) => if c = k then (j,some (c,prev t)) else wireTo π c j t

def undo (k : Bool) : X n → X n
  | (j,none) => (j,some (!k,0))
  | (j,some (c,t)) => if c = k then (j,some (c,advance t)) else wireFrom π c j t

def perm : Slot → Equiv.Perm (X n)
  | none => Equiv.refl _
  | some k =>
    ⟨go π k,undo π k,by
      rintro ⟨j,_ | ⟨c,t⟩⟩
      · simp [go,undo,wireFrom]
      by_cases hc : c = k
      · simp [go,undo,hc]
      have h : (!k) = c := (Bool.eq_not_of_ne hc).symm
      cases t using Fin.cases <;> simp [go,undo,wireTo,wireFrom,hc,shift_twice,h]
    ,by
      rintro ⟨j,_ | ⟨c,t⟩⟩
      · simp [go,undo,wireTo]
      by_cases hc : c = k
      · simp [go,undo,hc]
      have h : (!k) = c := (Bool.eq_not_of_ne hc).symm
      cases t using Fin.cases <;> simp [go,undo,wireTo,wireFrom,hc,shift_twice,h]⟩

theorem along (j : Fin n) (c : Bool) (t : Fin 17) :
    perm π (some c) (j,some (c,t)) = (j,some (c,prev t)) := by simp [perm,go]

theorem testOut (j : Fin n) (c : Bool) :
    perm π (some (!c)) (j,none) = (j,some (c,0)) := by simp [perm,go]

theorem testIn (j : Fin n) (c : Bool) :
    perm π (some (!c)) (j,some (c,0)) = (j,none) := by simp [perm,go,wireTo]

theorem across (j : Fin n) (c : Bool) (s : Fin 16) :
    perm π (some (!c)) (j,some (c,s.succ)) = (π s j,some (c,(shift s).succ)) := by
  simp [perm,go,wireTo]

theorem different (x : X n) : Function.Injective (fun i => perm π i x) := by
  have ht (f : Slot → X n)
      (hab : f (some false) ≠ f none) (hac : f (some true) ≠ f none)
      (hbc : f (some false) ≠ f (some true)) : Function.Injective f := by
    rintro (_ | (_ | _)) (_ | (_ | _)) <;> grind
  rcases x with ⟨j,_ | ⟨c,t⟩⟩
  · apply ht <;> simp [perm,go]
  cases t using Fin.cases with
  | zero =>
    cases c <;> apply ht <;> simp [perm,go,wireTo,prev_ne]
  | succ s =>
    have h := shift_prev s
    have h' := Ne.symm h
    cases c <;> apply ht <;>
      simp [perm,go,wireTo,prev_ne,shift_ne',h,h']

theorem back_different (y : X n) : Function.Injective (fun i => (perm π i).symm y) := by
  intro i k h
  apply different π ((perm π i).symm y)
  change perm π i ((perm π i).symm y) = perm π k ((perm π i).symm y)
  rw [Equiv.apply_symm_apply,show (perm π i).symm y = (perm π k).symm y from h,
    Equiv.apply_symm_apply]

def L (x : X n) : Vtx n := (0,encode n x)
def R (x : X n) : Vtx n := (1,encode n x)

theorem L_inj : Function.Injective (L (n := n)) :=
  fun _ _ he => (encode n).injective (congrArg Prod.snd he)

theorem R_inj : Function.Injective (R (n := n)) :=
  fun _ _ he => (encode n).injective (congrArg Prod.snd he)

theorem sides (v : Vtx n) : (∃ x, v = L x) ∨ (∃ y, v = R y) := by
  rcases v with ⟨s,x⟩
  fin_cases s
  · exact .inl ⟨(encode n).symm x,by simp [L]⟩
  · exact .inr ⟨(encode n).symm x,by simp [R]⟩

def pin (v : Vtx n) (i : Slot) : X n :=
  if v.1 = 0 then (encode n).symm v.2 else (perm π i).symm ((encode n).symm v.2)

@[simp] theorem pinL (x : X n) (i : Slot) : pin π (L x) i = x := by simp [pin,L]
@[simp] theorem pinR (x : X n) (i : Slot) :
    pin π (R x) i = (perm π i).symm x := by simp [pin,R]

def graph : SimpleGraph (Vtx n) where
  Adj v w := v.1 ≠ w.1 ∧ ∃ i, pin π v i = pin π w i
  symm := ⟨fun _ _ ⟨hn,i,he⟩ => ⟨Ne.symm hn,i,he.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem edge (x : X n) (i : Slot) : (graph π).Adj (L x) (R (perm π i x)) :=
  ⟨by change (0 : Fin 2) ≠ 1; decide, i,by simp⟩

theorem reverse_edge (y : X n) (i : Slot) :
    (graph π).Adj (R y) (L ((perm π i).symm y)) :=
  ⟨by change (1 : Fin 2) ≠ 0; decide, i,by simp⟩

theorem degree (v : Vtx n) : (univ.filter ((graph π).Adj v)).card = 3 := by
  have hs : Fintype.card Slot = 3 := by rw [Fintype.card_option,Fintype.card_bool]
  rcases sides v with ⟨x,rfl⟩ | ⟨y,rfl⟩
  · have he : univ.filter ((graph π).Adj (L x)) = univ.image (fun i => R (perm π i x)) := by
      ext w
      rw [mem_filter,mem_image]
      constructor
      · rintro ⟨_,hn,i,hi⟩
        rcases sides w with ⟨z,rfl⟩ | ⟨z,rfl⟩
        · exact (hn rfl).elim
        rw [pinL,pinR] at hi
        exact ⟨i,mem_univ _,congrArg R ((perm π i).eq_symm_apply.mp hi)⟩
      · rintro ⟨i,_,rfl⟩; exact ⟨mem_univ _,edge π _ _⟩
    rw [he,card_image_of_injective _ (fun _ _ h => different π x (R_inj h)),card_univ,hs]
  · have he : univ.filter ((graph π).Adj (R y)) =
        univ.image (fun i => L ((perm π i).symm y)) := by
      ext w
      rw [mem_filter,mem_image]
      constructor
      · rintro ⟨_,hn,i,hi⟩
        rcases sides w with ⟨z,rfl⟩ | ⟨z,rfl⟩
        · rw [pinR,pinL] at hi
          exact ⟨i,mem_univ _,congrArg L hi⟩
        exact (hn rfl).elim
      · rintro ⟨i,_,rfl⟩; exact ⟨mem_univ _,reverse_edge π _ _⟩
    rw [he,card_image_of_injective _ (fun _ _ h => back_different π y (L_inj h)),card_univ,hs]

end KahnDisproof.Cubic
