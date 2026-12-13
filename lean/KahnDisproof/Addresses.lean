module

public import KahnDisproof.OddPetersen
public import KahnDisproof.SharpPorts
public import KahnDisproof.Rows

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Digit

open Tests Petersen

abbrev Addr (q d m : ℕ) := Fin q ↪ (Fin d → Fin m)
abbrev Words (d m : ℕ) := Fin d → Word m
abbrev End (d m : ℕ) := Words d m × Role
def count (d m : ℕ) := 4 ^ (d * m)

variable {q d m : ℕ}

theorem words_card (d m : ℕ) : Fintype.card (Words d m) = count d m := by
  rw [Fintype.card_fun,Fintype.card_fin,word_card,count,mul_comm d,← pow_mul]

theorem marginal_word (j : Fin d) (f : Word m → ℕ) :
    4 ^ m * (∑ W : Words d m, f (W j)) = count d m * ∑ w, f w := by
  let e : Equiv.Perm (Words d m × Word m) :=
    ⟨fun p => (Function.update p.1 j p.2,p.1 j),
     fun p => (Function.update p.1 j p.2,p.1 j),
     by rintro ⟨w,x⟩; simp,by rintro ⟨w,x⟩; simp⟩
  have h := Equiv.sum_comp e (fun p => f (p.1 j))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simpa only [e,Equiv.coe_fn_mk,Function.update_self,sum_const,card_univ,words_card,
    word_card,smul_eq_mul,← mul_sum] using h.symm

variable (A : Addr q d m)

abbrev Shifts (i : Fin q) := ∀ j : Fin d, Shift (A i j)
abbrev Patch := Σ i, Shifts A i
abbrev Lamp := Patch A × Ed

theorem copy_size (i : Fin q) :
    4 ^ d * Fintype.card (Shifts A i) = count d m := by
  rw [Fintype.card_pi]
  have h := prod_congr (rfl : (univ : Finset (Fin d)) = univ) fun j _ => shift_card (A i j)
  rw [prod_mul_distrib,prod_const,prod_const,card_univ,Fintype.card_fin,← pow_mul,
    mul_comm m] at h
  exact h

def coords (c : Patch A) (r : Role) : Words d m :=
  fun j => atRole (q := m) ⟨A c.1 j,c.2 j⟩ r
def tip (c : Patch A) (r : Role) : End d m := (coords A c r,r)
def low (l : Lamp A) := tip A l.1 (petersenEdges l.2).1
def high (l : Lamp A) := tip A l.1 (petersenEdges l.2).2
def hits (x : End d m) (l : Lamp A) := x = low A l ∨ x = high A l
def free (W : Words d m) (i : Fin q) := ∀ j, A i j ∈ C (W j)

theorem separate (l : Lamp A) : low A l ≠ high A l :=
  fun h => different _ (congrArg Prod.snd h)

theorem pins (x : End d m) (l : Lamp A) :
    hits A x l ↔ tip A l.1 x.2 = x ∧ x.2 ∈ ends l.2 := by
  rcases x with ⟨w,r⟩
  simp only [hits,low,high,tip,Prod.mk.injEq,ends,mem_insert,mem_singleton]
  grind

theorem available (c : Patch A) (r : Role) : free A (coords A c r) c.1 :=
  fun j => own ⟨A c.1 j,c.2 j⟩ r

theorem unique_digit (l : Lamp A) (j : Fin d) (i : Fin m)
    (hl : i ∈ C ((low A l).1 j)) (hh : i ∈ C ((high A l).1 j)) : i = A l.1.1 j := by
  let t : Petersen.Light m := (⟨A l.1.1 j,l.1.2 j⟩,l.2)
  have he : i ∈ C (lo t).1 ∩ C (hi t).1 := mem_inter.mpr ⟨hl,hh⟩
  rw [unique_mode,mem_singleton] at he
  exact he

def inverse (x : End d m) (i : Fin q) : Patch A :=
  ⟨i,fun j => (through (x.1 j,x.2) (A i j)).2⟩

theorem inverse_iff (x : End d m) (i : Fin q) (c : Patch A) :
    (tip A c x.2 = x ∧ c.1 = i) ↔ free A x.1 i ∧ c = inverse A x i := by
  rcases x with ⟨w,r⟩
  rcases c with ⟨k,z⟩
  simp only [tip,Prod.mk.injEq,and_true]
  constructor
  · rintro ⟨he,hki⟩
    change k = i at hki
    subst i
    subst w
    refine ⟨available _ _ _,?_⟩
    unfold inverse
    congr 1
    funext j
    change z j = (through (atRole ⟨A k j,z j⟩ r,r) (A k j)).2
    funext t
    simp [through,atRole,t.property]
  · rintro ⟨hm,he⟩
    have hk : k = i := congrArg Sigma.fst he
    subst i
    have hz : z = (inverse A (w,r) k).2 := eq_of_heq (Sigma.mk.inj he).2
    subst z
    refine ⟨?_,rfl⟩
    funext j
    have ht := ((through_iff (w j,r) (A k j) (through (w j,r) (A k j))).mpr
      ⟨hm j,rfl⟩).1
    exact congrArg Prod.fst ht

theorem unique_lamp (l t : Lamp A) (ha : hits A (low A l) t) (hb : hits A (high A l) t) :
    l = t := by
  have hc (x) (h : hits A x t) : free A x.1 t.1.1 := by
    rcases h with h | h <;> subst x <;> exact available _ _ _
  have he : t.1.1 = l.1.1 := A.injective (funext fun j =>
    unique_digit A l j _ (hc _ ha j) (hc _ hb j))
  have h₁ := ((inverse_iff A (low A l) l.1.1 t.1).mp ⟨((pins _ _ _).mp ha).1,he⟩).2
  have h₂ := ((inverse_iff A (low A l) l.1.1 l.1).mp ⟨rfl,rfl⟩).2
  exact Prod.ext (h₂.trans h₁.symm)
    (simple _ _ ((pins _ _ _).mp ha).2 ((pins _ _ _).mp hb).2)

theorem lamps_at (x : End d m) (i : Fin q) (p : Ed → Prop) :
    ∑ l : Lamp A, mark (hits A x l ∧ l.1.1 = i ∧ p l.2) =
      mark (free A x.1 i) * ∑ e, mark (x.2 ∈ ends e ∧ p e) := by
  have he (c : Patch A) (e : Ed) :
      mark (hits A x (c,e) ∧ c.1 = i ∧ p e) =
        mark (c = inverse A x i) * (mark (free A x.1 i) * mark (x.2 ∈ ends e ∧ p e)) := by
    rw [← mark_and,← mark_and,pins]
    apply mark_congr
    change (tip A c x.2 = x ∧ x.2 ∈ ends e) ∧ c.1 = i ∧ p e ↔ _
    have := inverse_iff A x i c
    tauto
  rw [Fintype.sum_prod_type]
  simp only [he,← mul_sum,← sum_mul,mark_eq_sum,one_mul]

theorem lamps_count : 4 ^ d * Fintype.card (Lamp A) = q * count d m * 15 := by
  have h := sum_congr (rfl : (univ : Finset (Fin q)) = univ) fun i _ => copy_size A i
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  rw [Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,← mul_assoc,h]

end KahnDisproof.Digit
