module

public import KahnDisproof.Ports
public import KahnDisproof.Petersen

@[expose] public section

/-!
The 15 equation ports and ten endpoint ports of a word form one
slot type. Labels 0–3 denote the four Y variables, and 4–7 denote
the X variables for A, B, their symmetric difference and intersection.
The variable name retains the word only for Y variables.
-/

noncomputable section
open Finset

namespace KahnDisproof.Gadget

open Tests Ports Petersen

abbrev Var (q : ℕ) := Mask q ⊕ (Word q × Fin 4)
abbrev Slot := Fin 15 ⊕ Fin 10
abbrev Port (q : ℕ) := Word q × Slot
abbrev N (q : ℕ) := Node (Port q)
abbrev L (q : ℕ) := Link (Port q)
abbrev Eqn (q : ℕ) := Word q × Fin 5
variable {q : ℕ}

def cell (x : Fin 4) (y : Fin 4) := decide (y = x)
def deltaBit (x : Fin 4) := xor (fstBit x) (sndBit x)

def prescribed : Var q → Mask q
  | .inl a => a
  | .inr (w,x) => positions w (cell x)

def label : Slot → Fin 8
  | .inl j => ![0,1,2,3, 3,0,4, 2,0,5, 2,3,6, 0,7] j
  | .inr _ => 7

def table (w : Word q) : Fin 8 → Var q :=
  ![.inr (w,0), .inr (w,1), .inr (w,2), .inr (w,3),
    .inl (A w), .inl (B w), .inl (X w), .inl (C w)]

def column : Fin 8 → Fin 4 → Bool :=
  ![cell 0, cell 1, cell 2, cell 3, fstBit, sndBit, deltaBit, cell 0]

def name (p : Port q) := table p.1 (label p.2)
def polarity (p : Port q) := decide ((label p.2).val < 4)
def readNode (p : Port q) : N q := (p,0,polarity p)

def selected (n : N q) : Mask q :=
  univ.filter fun i => lit (decide (i ∈ prescribed (name n.1))) n.2.2

def coefficient (s : Slot) (b : Bool) (x : Fin 4) := lit (column (label s) x) b

theorem column_correct (w : Word q) (i : Fin q) (j : Fin 8) :
    decide (i ∈ prescribed (table w j)) = column j (w i) := by
  have hx : decide (i ∈ X w) = deltaBit (w i) := by
    apply Tests.decide_of_iff
    simp only [X, A, B, deltaBit, mem_symmDiff, mem_positions]
    cases fstBit (w i) <;> cases sndBit (w i) <;> decide
  fin_cases j
  · change decide (i ∈ positions w (cell 0)) = cell 0 (w i); simp
  · change decide (i ∈ positions w (cell 1)) = cell 1 (w i); simp
  · change decide (i ∈ positions w (cell 2)) = cell 2 (w i); simp
  · change decide (i ∈ positions w (cell 3)) = cell 3 (w i); simp
  · change decide (i ∈ positions w fstBit) = fstBit (w i); simp
  · change decide (i ∈ positions w sndBit) = sndBit (w i); simp
  · exact hx
  · change decide (i ∈ C w) = cell 0 (w i); simp [cell]

theorem selected_eq (w : Word q) (s : Slot) (t : Fin 17) (b : Bool) :
    selected (q := q) ((w,s),t,b) = positions w (coefficient s b) := by
  ext i
  simp only [selected, mem_filter, mem_univ, true_and, mem_positions, coefficient]
  change lit (decide (i ∈ prescribed (table w (label s)))) b = true ↔ _
  rw [column_correct]

def slots : Fin 5 → Finset (Fin 15) :=
  ![{0,1,2,3},{4,5,6},{7,8,9},{10,11,12},{13,14}]

def rowOf : Fin 15 → Fin 5 := ![0,0,0,0,1,1,1,2,2,2,3,3,3,4,4]

theorem slots_mem : ∀ j r, j ∈ slots r ↔ rowOf j = r := by decide +kernel
theorem slots_bound : ∀ r, (slots r).card ≤ 4 := by decide

def row (w : Word q) (r : Fin 5) := (slots r).image fun j => readNode (w, .inl j)

theorem row_sum (w : Word q) (r : Fin 5) (b : N q → ℕ) :
    ∑ n ∈ row w r, b n = ∑ j ∈ slots r, b (readNode (w, .inl j)) := by
  unfold row
  apply sum_image
  intro i _ j _ h
  exact Sum.inl.inj (congrArg (fun n : N q => n.1.2) h)

def vector (v : Fin 8 → Bool) (j : Fin 15) :=
  (lit (v (label (.inl j))) (decide ((label (.inl j)).val < 4))).toNat

theorem rows_iff (v : Fin 8 → Bool) :
    (∀ r, ∑ j ∈ slots r, vector v j = 1) ↔
      (v 0).toNat + (v 1).toNat + (v 2).toNat + (v 3).toNat = 1 ∧
      (v 3).toNat + (v 0).toNat + (!(v 4)).toNat = 1 ∧
      (v 2).toNat + (v 0).toNat + (!(v 5)).toNat = 1 ∧
      (v 2).toNat + (v 3).toNat + (!(v 6)).toNat = 1 ∧
      (v 0).toNat + (!(v 7)).toNat = 1 := by
  have calcRows (r : Fin 5) : ∑ j ∈ slots r, vector v j =
      ![(v 0).toNat + (v 1).toNat + (v 2).toNat + (v 3).toNat,
        (v 3).toNat + (v 0).toNat + (!(v 4)).toNat,
        (v 2).toNat + (v 0).toNat + (!(v 5)).toNat,
        (v 2).toNat + (v 3).toNat + (!(v 6)).toNat,
        (v 0).toNat + (!(v 7)).toNat] r := by
    fin_cases r
    · change (∑ j ∈ ({0,1,2,3} : Finset (Fin 15)), vector v j) =
        vector v 0 + vector v 1 + vector v 2 + vector v 3
      rw [sum_insert (show (0 : Fin 15) ∉ ({1,2,3} : Finset (Fin 15)) by decide),
        sum_insert (show (1 : Fin 15) ∉ ({2,3} : Finset (Fin 15)) by decide),
        sum_insert (show (2 : Fin 15) ∉ ({3} : Finset (Fin 15)) by decide),
        sum_singleton]
      omega
    · change (∑ j ∈ ({4,5,6} : Finset (Fin 15)), vector v j) =
        vector v 4 + vector v 5 + vector v 6
      rw [sum_insert (show (4 : Fin 15) ∉ ({5,6} : Finset (Fin 15)) by decide),
        sum_insert (show (5 : Fin 15) ∉ ({6} : Finset (Fin 15)) by decide),
        sum_singleton]
      omega
    · change (∑ j ∈ ({7,8,9} : Finset (Fin 15)), vector v j) =
        vector v 7 + vector v 8 + vector v 9
      rw [sum_insert (show (7 : Fin 15) ∉ ({8,9} : Finset (Fin 15)) by decide),
        sum_insert (show (8 : Fin 15) ∉ ({9} : Finset (Fin 15)) by decide),
        sum_singleton]
      omega
    · change (∑ j ∈ ({10,11,12} : Finset (Fin 15)), vector v j) =
        vector v 10 + vector v 11 + vector v 12
      rw [sum_insert (show (10 : Fin 15) ∉ ({11,12} : Finset (Fin 15)) by decide),
        sum_insert (show (11 : Fin 15) ∉ ({12} : Finset (Fin 15)) by decide),
        sum_singleton]
      omega
    · change (∑ j ∈ ({13,14} : Finset (Fin 15)), vector v j) =
        vector v 13 + vector v 14
      rw [sum_insert (show (13 : Fin 15) ∉ ({14} : Finset (Fin 15)) by decide),
        sum_singleton]
  simp_rw [calcRows]
  constructor
  · exact fun h => ⟨h 0, h 1, h 2, h 3, h 4⟩
  · rintro ⟨h₀,h₁,h₂,h₃,h₄⟩ r
    fin_cases r
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄

theorem bool_mark (x : Bool) : mark (x = true) = x.toNat := by cases x <;> simp

def onNode (i : Fin q) (n : N q) := mark (i ∈ selected n)

theorem partition (i : Fin q) (w : Word q) (r : Fin 5) :
    ∑ n ∈ row w r, onNode i n = 1 := by
  let v := fun j => column j (w i)
  have hv : ∀ r, ∑ j ∈ slots r, vector v j = 1 := by
    rw [rows_iff]
    unfold v
    generalize w i = x
    fin_cases x <;> decide
  rw [row_sum, ← hv r]
  refine sum_congr rfl fun j _ => ?_
  unfold onNode readNode polarity vector v
  rw [selected_eq, mem_positions, coefficient, bool_mark]

def mismatch (b : N q → ℕ) (val : Var q → Bool) (p : Port q) :=
  mark (b (readNode p) ≠ mark (lit (val (name p)) (polarity p) = true))

def readX (val : Var q → Bool) (a : Mask q) := val (.inl a)

theorem pass (w : Word q) (b : N q → ℕ) (val : Var q → Bool)
    (h : ∀ r, ∑ n ∈ row w r, b n = 1)
    (he : ∀ s, mismatch b val (w,s) = 0) : bad (readX val) w = 0 := by
  let v := fun j => val (table w j)
  have hv (r : Fin 5) : ∑ j ∈ slots r, vector v j = 1 := by
    rw [← h r, row_sum]
    refine sum_congr rfl fun j _ => ?_
    have ht := he (.inl j)
    unfold mismatch at ht
    have hn : b (readNode (w,.inl j)) =
        mark (lit (val (name (w,.inl j))) (polarity (w,.inl j)) = true) := by
      by_contra hh
      rw [mark_of hh] at ht
      contradiction
    rw [hn, bool_mark]
    rfl
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := (rows_iff v).mp hv
  exact mark_not (not_not.mpr
    (truth_table (v 4) (v 5) (v 6) (v 7) (v 0) (v 1) (v 2) (v 3) h₀ h₁ h₂ h₃ h₄))

end KahnDisproof.Gadget
