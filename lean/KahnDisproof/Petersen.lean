module

public import KahnDisproof.Tests

@[expose] public section

/-!
The outer cycle, inner cycle and spokes have indices 0–4, 5–9
and 10–14 respectively. A copy contains one shift for every coordinate
other than its mode. At a fixed endpoint and mode the inverse shift
recovers the unique candidate copy.
-/

noncomputable section
open Finset

namespace KahnDisproof.Petersen

open Tests

def petersenEdges : Fin 15 → Fin 10 × Fin 10 :=
  ![(0,1), (1,2), (2,3), (3,4), (4,0), (5,7), (6,8), (7,9), (8,5), (9,6), (0,5), (1,6), (2,7), (3,8), (4,9)]

def petersenMatching : Fin 6 → Finset (Fin 15) :=
  ![{10,11,12,13,14},
    {1,3,7,6,10},
    {2,4,8,7,11},
    {3,0,9,8,12},
    {4,1,5,9,13},
    {0,2,6,5,14}]

def petersenColor : Fin 10 → ZMod 4 := ![0,1,0,1,2,1,0,2,2,1]

def ends (e : Fin 15) : Finset (Fin 10) := {(petersenEdges e).1, (petersenEdges e).2}

theorem proper_shift : ∀ e, petersenColor (petersenEdges e).1 ≠
    petersenColor (petersenEdges e).2 := by decide

theorem different : ∀ e, (petersenEdges e).1 ≠ (petersenEdges e).2 := by decide

theorem simple : ∀ e f, (petersenEdges e).1 ∈ ends f →
    (petersenEdges e).2 ∈ ends f → e = f := by decide +kernel

theorem perfect : ∀ m, (petersenMatching m).card = 5 ∧
    ∀ r, ((petersenMatching m).filter (fun e => r ∈ ends e)).card = 1 := by
  decide +kernel

theorem twice : ∀ e, (univ.filter (fun m => e ∈ petersenMatching m)).card = 2 := by
  decide +kernel

theorem cubic : ∀ r, (univ.filter (fun e => r ∈ ends e)).card = 3 := by decide +kernel

theorem marginal (e : Fin 15) : ∑ m, mark (e ∈ petersenMatching m) = 2 := by
  rw [mark_sum, twice]

theorem covers (r : Fin 10) (m : Fin 6) :
    ∑ e, mark (r ∈ ends e ∧ e ∈ petersenMatching m) = 1 := by
  rw [mark_sum, ← (perfect m).2 r]
  congr 1
  ext e
  simp [and_comm]

def adjacent (e f : Fin 15) := ¬ Disjoint (ends e) (ends f)
instance (e f : Fin 15) : Decidable (adjacent e f) := by unfold adjacent; infer_instance

/- Expose edges in a connected order, checking already exposed neighbors
before choosing the next color. Each branch has at most three choices. -/
private def checkPetersen : Bool :=
  let cs : List (Fin 3) := [0, 1, 2]
  cs.all fun x0 =>
  cs.all fun x1 => if x1 == x0 then true else
  cs.all fun x11 => if x11 == x0 then true else if x11 == x1 then true else
  cs.all fun x2 => if x2 == x1 then true else
  cs.all fun x12 => if x12 == x1 then true else if x12 == x2 then true else
  cs.all fun x3 => if x3 == x2 then true else
  cs.all fun x13 => if x13 == x2 then true else if x13 == x3 then true else
  cs.all fun x4 => if x4 == x0 then true else if x4 == x3 then true else
  cs.all fun x10 => if x10 == x0 then true else if x10 == x4 then true else
  cs.all fun x14 => if x14 == x3 then true else if x14 == x4 then true else
  cs.all fun x5 => if x5 == x12 then true else if x5 == x10 then true else
  cs.all fun x7 => if x7 == x12 then true else if x7 == x14 then true else if x7 == x5 then true else
  cs.all fun x9 => if x9 == x11 then true else if x9 == x14 then true else if x9 == x7 then true else
  cs.all fun x6 => if x6 == x11 then true else if x6 == x13 then true else if x6 == x9 then true else
  cs.all fun x8 => if x8 == x13 then true else if x8 == x10 then true else if x8 == x5 then true else
    if x8 == x6 then true else false

private theorem checkPetersen_ok : checkPetersen = true := by decide

private theorem mem_fin3 (x : Fin 3) : x ∈ ([0, 1, 2] : List (Fin 3)) := by
  fin_cases x <;> simp

private theorem if_ne_true {a b : Fin 3} {q : Bool}
    (h : (if (a == b) = true then true else q) = true) (hne : a ≠ b) : q = true := by
  have hne' : ¬ (a == b) = true := fun heq => hne (eq_of_beq heq)
  simpa [hne'] using h

theorem impossible :
    ∀ x0 : Fin 3,
    ∀ x1 : Fin 3, x1 ≠ x0 →
    ∀ x11 : Fin 3, x11 ≠ x0 → x11 ≠ x1 →
    ∀ x2 : Fin 3, x2 ≠ x1 →
    ∀ x12 : Fin 3, x12 ≠ x1 → x12 ≠ x2 →
    ∀ x3 : Fin 3, x3 ≠ x2 →
    ∀ x13 : Fin 3, x13 ≠ x2 → x13 ≠ x3 →
    ∀ x4 : Fin 3, x4 ≠ x0 → x4 ≠ x3 →
    ∀ x10 : Fin 3, x10 ≠ x0 → x10 ≠ x4 →
    ∀ x14 : Fin 3, x14 ≠ x3 → x14 ≠ x4 →
    ∀ x5 : Fin 3, x5 ≠ x12 → x5 ≠ x10 →
    ∀ x7 : Fin 3, x7 ≠ x12 → x7 ≠ x14 → x7 ≠ x5 →
    ∀ x9 : Fin 3, x9 ≠ x11 → x9 ≠ x14 → x9 ≠ x7 →
    ∀ x6 : Fin 3, x6 ≠ x11 → x6 ≠ x13 → x6 ≠ x9 →
    ∀ x8 : Fin 3, x8 ≠ x13 → x8 ≠ x10 → x8 ≠ x5 → x8 ≠ x6 →
    False := by
  intro x0 x1 h10 x11 h110 h111 x2 h21 x12 h121 h122 x3 h32 x13 h132 h133
    x4 h40 h43 x10 h100 h104 x14 h143 h144 x5 h512 h510 x7 h712 h714 h75
    x9 h911 h914 h97 x6 h611 h613 h69 x8 h813 h810 h85 h86
  have h := checkPetersen_ok
  unfold checkPetersen at h
  have h := List.all_eq_true.mp h x0 (mem_fin3 x0)
  have h := if_ne_true (List.all_eq_true.mp h x1 (mem_fin3 x1)) h10
  have h := if_ne_true (if_ne_true (List.all_eq_true.mp h x11 (mem_fin3 x11)) h110) h111
  have h := if_ne_true (List.all_eq_true.mp h x2 (mem_fin3 x2)) h21
  have h := if_ne_true (if_ne_true (List.all_eq_true.mp h x12 (mem_fin3 x12)) h121) h122
  have h := if_ne_true (List.all_eq_true.mp h x3 (mem_fin3 x3)) h32
  have h := if_ne_true (if_ne_true (List.all_eq_true.mp h x13 (mem_fin3 x13)) h132) h133
  have h := if_ne_true (if_ne_true (List.all_eq_true.mp h x4 (mem_fin3 x4)) h40) h43
  have h := if_ne_true (if_ne_true (List.all_eq_true.mp h x10 (mem_fin3 x10)) h100) h104
  have h := if_ne_true (if_ne_true (List.all_eq_true.mp h x14 (mem_fin3 x14)) h143) h144
  have h := if_ne_true (if_ne_true (List.all_eq_true.mp h x5 (mem_fin3 x5)) h512) h510
  have h := if_ne_true (if_ne_true (if_ne_true (List.all_eq_true.mp h x7 (mem_fin3 x7)) h712) h714) h75
  have h := if_ne_true (if_ne_true (if_ne_true (List.all_eq_true.mp h x9 (mem_fin3 x9)) h911) h914) h97
  have h := if_ne_true (if_ne_true (if_ne_true (List.all_eq_true.mp h x6 (mem_fin3 x6)) h611) h613) h69
  have h := if_ne_true (if_ne_true (if_ne_true (if_ne_true (List.all_eq_true.mp h x8 (mem_fin3 x8)) h813) h810) h85) h86
  exact Bool.noConfusion h

theorem no_three (c : Fin 15 → Fin 3)
    (hp : ∀ e f, e ≠ f → adjacent e f → c e ≠ c f) : False := by
  exact impossible (c 0)
    (c 1) (hp 1 0 (by decide) (by decide))
    (c 11) (hp 11 0 (by decide) (by decide)) (hp 11 1 (by decide) (by decide))
    (c 2) (hp 2 1 (by decide) (by decide))
    (c 12) (hp 12 1 (by decide) (by decide)) (hp 12 2 (by decide) (by decide))
    (c 3) (hp 3 2 (by decide) (by decide))
    (c 13) (hp 13 2 (by decide) (by decide)) (hp 13 3 (by decide) (by decide))
    (c 4) (hp 4 0 (by decide) (by decide)) (hp 4 3 (by decide) (by decide))
    (c 10) (hp 10 0 (by decide) (by decide)) (hp 10 4 (by decide) (by decide))
    (c 14) (hp 14 3 (by decide) (by decide)) (hp 14 4 (by decide) (by decide))
    (c 5) (hp 5 12 (by decide) (by decide)) (hp 5 10 (by decide) (by decide))
    (c 7) (hp 7 12 (by decide) (by decide)) (hp 7 14 (by decide) (by decide)) (hp 7 5 (by decide) (by decide))
    (c 9) (hp 9 11 (by decide) (by decide)) (hp 9 14 (by decide) (by decide)) (hp 9 7 (by decide) (by decide))
    (c 6) (hp 6 11 (by decide) (by decide)) (hp 6 13 (by decide) (by decide)) (hp 6 9 (by decide) (by decide))
    (c 8) (hp 8 13 (by decide) (by decide)) (hp 8 10 (by decide) (by decide)) (hp 8 5 (by decide) (by decide)) (hp 8 6 (by decide) (by decide))

variable {q : ℕ}

abbrev Shift {q : ℕ} (i : Fin q) := {j : Fin q // j ≠ i} → Fin 4
abbrev Copy (q : ℕ) := Σ i : Fin q, Shift i
abbrev Light (q : ℕ) := Copy q × Fin 15
abbrev Endpoint (q : ℕ) := Word q × Fin 10

def shift (r : Fin 10) : Equiv.Perm (Fin 4) :=
  show Equiv.Perm (ZMod 4) from Equiv.addRight (petersenColor r)

theorem shift_neq : ∀ e x, shift (petersenEdges e).1 x ≠ shift (petersenEdges e).2 x := by
  decide +kernel

def atRole (c : Copy q) (r : Fin 10) : Word q :=
  fun j => if h : j = c.1 then 0 else shift r (c.2 ⟨j,h⟩)

def point (c : Copy q) (r : Fin 10) : Endpoint q := (atRole c r, r)
def lo (l : Light q) := point l.1 (petersenEdges l.2).1
def hi (l : Light q) := point l.1 (petersenEdges l.2).2
def mode (l : Light q) := l.1.1
def touch (x : Endpoint q) (l : Light q) := x = lo l ∨ x = hi l

theorem lo_ne_hi (l : Light q) : lo l ≠ hi l := fun h => different _ (congrArg Prod.snd h)

theorem touch_iff (x : Endpoint q) (l : Light q) :
    touch x l ↔ point l.1 x.2 = x ∧ x.2 ∈ ends l.2 := by
  rcases x with ⟨w,r⟩
  simp only [touch, lo, hi, point, Prod.mk.injEq, ends, mem_insert, mem_singleton]
  grind

theorem own (c : Copy q) (r : Fin 10) : c.1 ∈ C (atRole c r) := by
  simp [atRole]

theorem unique_mode (l : Light q) : C (lo l).1 ∩ C (hi l).1 = {mode l} := by
  ext i
  rw [mem_inter, mem_singleton]
  constructor
  · rintro ⟨ha,hb⟩
    by_contra hn
    change i ≠ l.1.1 at hn
    simp [lo, point, atRole, hn] at ha
    simp [hi, point, atRole, hn] at hb
    exact shift_neq l.2 _ (ha.trans hb.symm)
  · rintro rfl
    exact ⟨own _ _, own _ _⟩

def through (x : Endpoint q) (i : Fin q) : Copy q :=
  ⟨i, fun j => (shift x.2).symm (x.1 j.val)⟩

theorem through_iff (x : Endpoint q) (i : Fin q) (c : Copy q) :
    (point c x.2 = x ∧ c.1 = i) ↔ i ∈ C x.1 ∧ c = through x i := by
  rcases x with ⟨w,r⟩
  rcases c with ⟨k,z⟩
  simp only [point, Prod.mk.injEq, and_true]
  constructor
  · rintro ⟨he, rfl⟩
    subst w
    refine ⟨own _ _, ?_⟩
    unfold through
    congr 1
    funext j
    simp [atRole, j.property]
  · rintro ⟨hm, he⟩
    have hk : k = i := congrArg Sigma.fst he
    subst i
    have hz : z = (through (w,r) k).2 := eq_of_heq (Sigma.mk.inj he).2
    subst z
    refine ⟨?_, rfl⟩
    funext j
    by_cases hj : j = k
    · subst j; simpa [atRole, eq_comm] using (mem_C w k).mp hm
    · simp [atRole, hj, through]

theorem both_ends (l t : Light q) (ha : touch (lo l) t) (hb : touch (hi l) t) :
    l = t := by
  have hc (x : Endpoint q) (h : touch x t) : mode t ∈ C x.1 := by
    rcases h with h | h <;> subst x <;> exact own _ _
  have he := mem_inter.mpr ⟨hc _ ha, hc _ hb⟩
  rw [unique_mode, mem_singleton] at he
  have h₁ := ((through_iff (lo l) (mode l) t.1).mp ⟨((touch_iff _ _).mp ha).1, he⟩).2
  have h₂ := ((through_iff (lo l) (mode l) l.1).mp ⟨rfl,rfl⟩).2
  exact Prod.ext (h₂.trans h₁.symm)
    (simple _ _ ((touch_iff _ _).mp ha).2 ((touch_iff _ _).mp hb).2)

theorem star (x : Endpoint q) (i : Fin q) (p : Fin 15 → Prop) :
    ∑ l : Light q, mark (touch x l ∧ mode l = i ∧ p l.2) =
      mark (i ∈ C x.1) * ∑ e, mark (x.2 ∈ ends e ∧ p e) := by
  have he (c : Copy q) (e : Fin 15) :
      mark (touch x (c,e) ∧ mode (c,e) = i ∧ p e) =
        mark (c = through x i) * (mark (i ∈ C x.1) * mark (x.2 ∈ ends e ∧ p e)) := by
    rw [← mark_and, ← mark_and, touch_iff]
    unfold mode
    apply mark_congr
    change (point c x.2 = x ∧ x.2 ∈ ends e) ∧ c.1 = i ∧ p e ↔ _
    have := through_iff x i c
    tauto
  rw [Fintype.sum_prod_type]
  simp only [he, ← mul_sum, ← sum_mul, mark_eq_sum, one_mul]

theorem light_degree (x : Endpoint q) :
    ∑ l, mark (touch x l) = 3 * (C x.1).card := by
  have h (i : Fin q) :
      (∑ l, mark (touch x l ∧ mode l = i)) = mark (i ∈ C x.1) * 3 := by
    have ht : ∑ e, mark (x.2 ∈ ends e) = 3 := by rw [mark_sum, cubic]
    simpa only [and_true, ht] using star x i (fun _ => True)
  have hh := sum_congr (rfl : (univ : Finset (Fin q)) = univ) fun i _ => h i
  rw [sum_comm, ← sum_mul, mark_mem_sum, mul_comm] at hh
  have hm (l : Light q) : ∑ i, mark (touch x l ∧ mode l = i) = mark (touch x l) := by
    simp_rw [mark_and, ← mul_sum]
    rw [sum_mark_eq]
    simp
  simpa only [hm] using hh

theorem shift_card (i : Fin q) : 4 * Fintype.card (Shift i) = 4 ^ q := by
  have hc : Fintype.card {j : Fin q // j ≠ i} = q - 1 := by
    rw [Fintype.card_subtype, show (univ.filter (fun j => j ≠ i)) = univ.erase i by
      ext; simp, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hi := i.isLt
  rw [Fintype.card_fun, Fintype.card_fin, hc, ← pow_succ', Nat.sub_add_cancel (by omega)]

end KahnDisproof.Petersen
