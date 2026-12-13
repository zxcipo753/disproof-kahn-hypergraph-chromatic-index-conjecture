module

public import KahnDisproof.Addresses

@[expose] public section

/-!
Each digit has two five-row tests. The first evaluates the two masks.
The second evaluates the conjunction of the running prefix and the
new intersection. At position zero its two inputs coincide.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Digit

open Tests Ports Petersen
open Gadget (label column vector slots rowOf slots_mem slots_bound rows_iff bool_mark)

abbrev Stage (d : ℕ) := Fin d × Bool
abbrev Test (d m : ℕ) := Words d m × Stage d
abbrev Var (d m : ℕ) := (Fin d × Mask m) ⊕ (Test d m × Fin 8)
abbrev Port (d m : ℕ) := (Test d m × Fin 15) ⊕ End d m
abbrev N (d m : ℕ) := Node (Port d m)
abbrev Eqn (d m : ℕ) := Test d m × Fin 5
variable {q d m : ℕ}

def prior (j : Fin d) : Fin d := ⟨j.val - 1,by omega⟩
def out (W : Words d m) (j : Fin d) : Var d m := .inr ((W,j,true),7)
def input (W : Words d m) (j : Fin d) : Var d m :=
  if j.val = 0 then .inl (j,C (W j)) else out W (prior j)

def table (t : Test d m) : Fin 8 → Var d m :=
  let W := t.1
  let j := t.2.1
  if t.2.2 then
    ![.inr (t,0),.inr (t,1),.inr (t,2),.inr (t,3),
      input W j,.inl (j,C (W j)),.inr (t,6),.inr (t,7)]
  else
    ![.inr (t,0),.inr (t,1),.inr (t,2),.inr (t,3),
      .inl (j,A (W j)),.inl (j,B (W j)),.inl (j,X (W j)),.inl (j,C (W j))]

def prefixBit (f : Fin d → Bool) (j : Fin d) :=
  decide (∀ k : Fin d, k.val ≤ j.val → f k = true)

theorem scan (f : Fin d → Bool) (j : Fin d) : prefixBit f j =
    ((if j.val = 0 then f j else prefixBit f (prior j)) && f j) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true]
  by_cases h : j.val = 0
  · rw [ite_eq_left h]
    simp only [prefixBit,decide_eq_true_eq]
    constructor
    · exact fun hp => ⟨hp j le_rfl,hp j le_rfl⟩
    · intro hp k hk; rw [show k = j by omega]; exact hp.1
  · rw [ite_eq_right h]
    rw [prefixBit,prefixBit,decide_eq_true_eq,decide_eq_true_eq]
    dsimp only [prior]
    constructor
    · exact fun hp => ⟨fun k hk => hp k (by omega),hp j le_rfl⟩
    · intro hp k hk
      by_cases he : k = j
      · rw [he]; exact hp.2
      · exact hp.1 k (by omega)

theorem scan_unique (f g : Fin d → Bool)
    (h : ∀ j, g j = ((if j.val = 0 then f j else g (prior j)) && f j)) (j : Fin d) :
    g j = prefixBit f j := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    induction j using Fin.induction with
    | zero =>
      rw [h,scan,ite_eq_left (show (0 : Fin (d+1)).val = 0 from rfl),
        ite_eq_left (show (0 : Fin (d+1)).val = 0 from rfl)]
    | succ i ih =>
      have hn : i.succ.val ≠ 0 := by simp
      have he : prior i.succ = i.castSucc := by ext; simp [prior]
      rw [h,scan,ite_eq_right hn,ite_eq_right hn,he,ih]

variable (a : Addr q d m)

def flags (i : Fin q) (W : Words d m) (j : Fin d) := decide (a i j ∈ C (W j))

def symbol (i : Fin q) (t : Test d m) :=
  let j := t.2.1
  let f := flags a i t.1
  if t.2.2 then encode (if j.val = 0 then f j else prefixBit f (prior j)) (f j)
  else t.1 j (a i j)

def plantedBit (i : Fin q) : Var d m → Bool
  | .inl (j,S) => decide (a i j ∈ S)
  | .inr (t,k) => column k (symbol a i t)

theorem gate_output (i : Fin q) (W : Words d m) (j : Fin d) :
    plantedBit a i (out W j) = prefixBit (flags a i W) j := by
  have he : ∀ x y, column 7 (encode x y) = (x && y) := by decide
  rw [scan]
  exact he _ _

theorem column_eq (i : Fin q) (t : Test d m) (k : Fin 8) :
    plantedBit a i (table t k) = column k (symbol a i t) := by
  rcases t with ⟨W,j,b⟩
  cases b
  · have h := Gadget.column_correct (W j) (a i j) k
    fin_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · exact h
    · exact h
    · exact h
    · exact h
  · let f := flags a i W
    let x := if j.val = 0 then f j else prefixBit f (prior j)
    have h₄ : ∀ x y, column 4 (encode x y) = x := by decide
    have h₅ : ∀ x y, column 5 (encode x y) = y := by decide
    have hx : plantedBit a i (input W j) = x := by
      unfold input x
      split
      · rfl
      · exact gate_output a i W (prior j)
    fin_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hx.trans (h₄ x (f j)).symm
    · exact (h₅ x (f j)).symm
    · rfl
    · rfl

variable [NeZero d]

def lastDigit (d : ℕ) [NeZero d] : Fin d := ⟨d-1,by have := NeZero.pos d; omega⟩

theorem final_bit (f : Fin d → Bool) :
    prefixBit f (lastDigit d) = true ↔ ∀ j, f j = true := by
  unfold prefixBit lastDigit
  rw [decide_eq_true_eq]
  exact ⟨fun h j => h j (by have := j.isLt; change j.val ≤ d - 1; omega),fun h j _ => h j⟩

def name : Port d m → Var d m
  | .inl (t,j) => table t (label (.inl j))
  | .inr x => out x.1 (lastDigit d)

def polarity : Port d m → Bool
  | .inl (_,j) => decide ((label (.inl j)).val < 4)
  | .inr _ => false

def readNode (p : Port d m) : N d m := (p,0,polarity p)
def onNode (i : Fin q) (n : N d m) := mark (lit (plantedBit a i (name n.1)) n.2.2 = true)
def row (t : Test d m) (r : Fin 5) := (slots r).image fun j => readNode (.inl (t,j))

omit [NeZero d] in
theorem row_sum (t : Test d m) (r : Fin 5) (b : N d m → ℕ) :
    ∑ n ∈ row t r, b n = ∑ j ∈ slots r, b (readNode (.inl (t,j))) := by
  apply sum_image
  intro i _ j _ h
  exact congrArg Prod.snd (Sum.inl.inj (congrArg (fun n : N d m => n.1) h))

theorem partition (i : Fin q) (t : Test d m) (r : Fin 5) :
    ∑ n ∈ row t r, onNode a i n = 1 := by
  let v := fun j => column j (symbol a i t)
  have hv : ∀ r, ∑ j ∈ slots r, vector v j = 1 := by
    rw [rows_iff]
    unfold v
    generalize symbol a i t = x
    fin_cases x <;> decide
  rw [row_sum,← hv r]
  refine sum_congr rfl fun j _ => ?_
  simp only [onNode,readNode,name,polarity,column_eq,bool_mark]
  rfl

theorem linking (i : Fin q) (l : Link (Port d m)) :
    onNode a i (left l) + onNode a i (right (wire name) l) = 1 := by
  have hn : name (right (wire name) l).1 = name (left l).1 ∧
      (left l).2.2 = true ∧ (right (wire name) l).2.2 = false := by
    rcases l with ((⟨p,t⟩ | ⟨p,t⟩) | ⟨s,p⟩) <;> simp [left,right,wire_name]
  simp only [onNode,hn.1,hn.2.1,hn.2.2,lit]
  cases plantedBit a i (name (left l).1) <;> simp

theorem end_value (i : Fin q) (x : End d m) :
    onNode a i (readNode (.inr x)) = mark (¬ free a x.1 i) := by
  change mark ((!plantedBit a i (out x.1 (lastDigit d))) = true) = _
  rw [gate_output]
  apply mark_congr
  have aux (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  rw [aux,final_bit]
  simp only [flags,decide_eq_true_eq,free]

def mismatch (b : N d m → ℕ) (z : Var d m → Bool) (p : Port d m) :=
  mark (b (readNode p) ≠ mark (lit (z (name p)) (polarity p) = true))

def identities (v : Fin 8 → Bool) :=
  v 6 = xor (v 4) (v 5) ∧ v 7 = (v 4 && v 5)

def failed (z : Var d m → Bool) (t : Test d m) :=
  mark (¬ identities (fun j => z (table t j)))

theorem pass (t : Test d m) (b : N d m → ℕ) (z : Var d m → Bool)
    (h : ∀ r, ∑ n ∈ row t r, b n = 1)
    (he : ∀ j, mismatch b z (.inl (t,j)) = 0) : failed z t = 0 := by
  let v := fun j => z (table t j)
  have hv (r : Fin 5) : ∑ j ∈ slots r, vector v j = 1 := by
    rw [← h r,row_sum]
    refine sum_congr rfl fun j _ => ?_
    have ht := he j
    unfold mismatch at ht
    have hn : b (readNode (.inl (t,j))) =
        mark (lit (z (name (.inl (t,j)))) (polarity (.inl (t,j))) = true) := by
      by_contra hh
      rw [mark_of hh] at ht
      contradiction
    rw [hn]; exact (bool_mark _).symm
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := (rows_iff v).mp hv
  exact mark_not (not_not.mpr
    (truth_table (v 4) (v 5) (v 6) (v 7) (v 0) (v 1) (v 2) (v 3) h₀ h₁ h₂ h₃ h₄))

end KahnDisproof.Digit
