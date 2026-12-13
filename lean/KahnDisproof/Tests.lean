module

public import KahnDisproof.Walsh

@[expose] public section

/-!
Lemma 3.1. Symbols 0, 1, 2 and 3 represent 11, 00, 01 and 10.
The word equivalence transports the uniform estimates to ordered pairs
of subsets. Resampling a coordinate preserves the sum over all words
and a fresh symbol. Resampling twice tests the intersection identity.
-/

noncomputable section
open Finset

namespace KahnDisproof.Tests

abbrev Word (q : ℕ) := Fin q → Fin 4
variable {q : ℕ}

def fstBit (x : Fin 4) := decide (x = 0 ∨ x = 3)
def sndBit (x : Fin 4) := decide (x = 0 ∨ x = 2)
def encode (a b : Bool) : Fin 4 :=
  if a then (if b then 0 else 3) else (if b then 2 else 1)

def positions (w : Word q) (b : Fin 4 → Bool) : Mask q := univ.filter fun i => b (w i)
def A (w : Word q) := positions w fstBit
def B (w : Word q) := positions w sndBit
def C (w : Word q) := positions w (fun x => decide (x = 0))
def X (w : Word q) := symmDiff (A w) (B w)

@[simp] theorem mem_positions (w : Word q) (b : Fin 4 → Bool) (i : Fin q) :
    i ∈ positions w b ↔ b (w i) = true := by simp [positions]

@[simp] theorem mem_C (w : Word q) (i : Fin q) : i ∈ C w ↔ w i = 0 := by simp [C]

theorem C_eq (w : Word q) : C w = A w ∩ B w := by
  ext i
  simp only [mem_C, mem_inter, A, B, mem_positions]
  exact (show ∀ x, x = 0 ↔ fstBit x = true ∧ sndBit x = true by decide) (w i)

theorem decide_of_iff {p : Prop} [Decidable p] {b : Bool} (h : p ↔ b = true) :
    decide p = b := by
  cases b <;> simp_all

def wordEquiv (q : ℕ) : Word q ≃ Mask q × Mask q where
  toFun w := (A w, B w)
  invFun p i := encode (decide (i ∈ p.1)) (decide (i ∈ p.2))
  left_inv w := by
    funext i
    have ha : decide (i ∈ A w) = fstBit (w i) := decide_of_iff (mem_positions w fstBit i)
    have hb : decide (i ∈ B w) = sndBit (w i) := decide_of_iff (mem_positions w sndBit i)
    change encode (decide (i ∈ A w)) (decide (i ∈ B w)) = w i
    rw [ha,hb]
    exact (show ∀ x, encode (fstBit x) (sndBit x) = x by decide) (w i)
  right_inv := by
    rintro ⟨a,b⟩
    apply Prod.ext
    · ext i
      by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
        simp [A, ha, hb, encode, fstBit]
    · ext i
      by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
        simp [B, ha, hb, encode, sndBit]

theorem word_sum (f : Mask q → Mask q → ℕ) :
    ∑ w : Word q, f (A w) (B w) = ∑ a, ∑ b, f a b := by
  exact (Equiv.sum_comp (wordEquiv q) (fun p => f p.1 p.2)).trans
    (Fintype.sum_prod_type (fun p : Mask q × Mask q => f p.1 p.2))

theorem word_card (q : ℕ) : Fintype.card (Word q) = 4 ^ q := by simp [Word]

/-- The five rows, written with their actual literal signs. -/
theorem truth_table :
    ∀ a b x c y₀ y₁ y₂ y₃ : Bool,
    y₀.toNat + y₁.toNat + y₂.toNat + y₃.toNat = 1 →
    y₃.toNat + y₀.toNat + (!a).toNat = 1 →
    y₂.toNat + y₀.toNat + (!b).toNat = 1 →
    y₂.toNat + y₃.toNat + (!x).toNat = 1 →
    y₀.toNat + (!c).toNat = 1 → x = xor a b ∧ c = (a && b) := by
  intro a b x c y₀ y₁ y₂ y₃
  cases a <;> cases b <;> cases x <;> cases c <;> cases y₀ <;> cases y₁ <;> cases y₂ <;> cases y₃ <;> decide

def bad (f : Mask q → Bool) (w : Word q) : ℕ :=
  mark (¬(f (X w) = xor (f (A w)) (f (B w)) ∧ f (C w) = (f (A w) && f (B w))))

def productErr (f : Mask q → Bool) (S : Mask q) (w : Word q) :=
  mark (f (C w) ≠ (parity S (A w) && parity S (B w)))

theorem product_bound (f : Mask q → Bool) :
    ∃ S, 2 ^ q * (∑ a, mark (f a ≠ parity S a)) ≤ ∑ w, bad f w ∧
      (∑ w, productErr f S w) ≤ 3 * ∑ w, bad f w := by
  obtain ⟨S, hs⟩ := blr f
  rw [← word_sum] at hs
  let d := fun a => mark (f a ≠ parity S a)
  have he : 2 ^ q * (∑ a, d a) ≤ ∑ w, bad f w := by
    apply hs.trans
    refine sum_le_sum fun w _ => ?_
    unfold bad linearErr X
    by_cases h : f (symmDiff (A w) (B w)) = xor (f (A w)) (f (B w))
    · simp [h]
    · simp [h]
  have ha : (∑ w, d (A w)) ≤ ∑ w, bad f w := by
    rw [word_sum (fun a _ => d a)]
    simpa only [sum_const, card_univ, mask_card, smul_eq_mul, ← mul_sum] using he
  have hb : (∑ w, d (B w)) ≤ ∑ w, bad f w := by
    rw [word_sum (fun _ b => d b)]
    simpa only [sum_const, card_univ, mask_card, smul_eq_mul] using he
  refine ⟨S, he, ?_⟩
  calc
    _ ≤ ∑ w, (bad f w + d (A w) + d (B w)) := by
      refine sum_le_sum fun w _ => ?_
      by_cases h : f (X w) = xor (f (A w)) (f (B w)) ∧ f (C w) = (f (A w) && f (B w))
      · by_cases ha : f (A w) = parity S (A w)
        · by_cases hb : f (B w) = parity S (B w)
          · have ht : productErr f S w = 0 := mark_not (not_not.mpr (by rw [h.2,ha,hb]))
            rw [ht]; exact Nat.zero_le _
          · have ht : d (B w) = 1 := mark_of hb
            exact (mark_le _).trans (by omega)
        · have ht : d (A w) = 1 := mark_of ha
          exact (mark_le _).trans (by omega)
      · have ht : bad f w = 1 := mark_of h
        exact (mark_le _).trans (by omega)
    _ ≤ _ := by rw [sum_add_distrib, sum_add_distrib]; omega

/-- Swap one coordinate and an external symbol. This also supplies the
finite averaging identity used for second moments. -/
def resample (i : Fin q) : Equiv.Perm (Word q × Fin 4) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv := by rintro ⟨w,x⟩; simp
  right_inv := by rintro ⟨w,x⟩; simp

theorem sum_update {R : Type} [AddCommMonoid R] (i : Fin q) (h : Word q → R) :
    ∑ w, ∑ x : Fin 4, h (Function.update w i x) = 4 • ∑ w, h w := by
  have he := Equiv.sum_comp (resample i) (fun p => h p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  exact he.trans (by rw [sum_comm]; simp)

theorem parity_add (S T R : Mask q) :
    parity S (symmDiff T R) = xor (parity S T) (parity S R) := by
  apply sign_injective
  rw [sign_xor, sign_parity, sign_parity, sign_parity, psi_add]

theorem parity_update {S : Mask q} {i : Fin q} (hi : i ∈ S) (w : Word q)
    (b : Fin 4 → Bool) (hb : b 1 = false) (x : Fin 4) :
    parity S (positions (Function.update w i x) b) =
      xor (parity S (positions (Function.update w i 1) b)) (b x) := by
  have he : positions (Function.update w i x) b =
      symmDiff (positions (Function.update w i 1) b) (if b x then {i} else ∅) := by
    ext k
    by_cases h : k = i
    · subst k
      cases hx : b x <;> simp [mem_symmDiff, hb, hx]
    · cases b x <;> simp [mem_symmDiff, h]
  rw [he, parity_add]
  congr 1
  cases b x
  · norm_num [parity, ψ]
  · simp [parity, psi_single, hi]

def replaceTwo (w : Word q) (i j : Fin q) (x y : Fin 4) : Word q :=
  Function.update (Function.update w j y) i x

theorem parity_two {S : Mask q} {i j : Fin q} (hi : i ∈ S) (hj : j ∈ S)
    (hne : i ≠ j) (w : Word q) (b : Fin 4 → Bool) (hb : b 1 = false) (x y : Fin 4) :
    parity S (positions (replaceTwo w i j x y) b) =
      xor (xor (parity S (positions (replaceTwo w i j 1 1) b)) (b y)) (b x) := by
  have comm (z : Fin 4) : replaceTwo w i j 1 z =
      Function.update (Function.update w i 1) j z := by
    funext k
    by_cases h : k = i
    · subst k; simp [replaceTwo, Function.update_of_ne hne]
    · by_cases hk : k = j
      · subst k; simp [replaceTwo, Function.update_of_ne hne.symm]
      · simp [replaceTwo, Function.update_of_ne h, Function.update_of_ne hk]
  change parity S (positions (Function.update (Function.update w j y) i x) b) = _
  rw [parity_update hi _ b hb]
  change xor (parity S (positions (replaceTwo w i j 1 y) b)) _ = _
  rw [comm y, comm 1, parity_update hj _ b hb]

def outcome (a b : Bool) (x y : Fin 4) :=
  (xor (xor a (fstBit y)) (fstBit x) && xor (xor b (sndBit y)) (sndBit x))

/-- The two nonzero symbols translate the two parity bits. The
unchanged pair has three preimages and each other pair has two. -/
theorem nine_fibers :
    ∀ a b c d : Bool, (∑ y : Fin 4, ∑ x : Fin 4,
      if x ≠ 0 ∧ y ≠ 0 ∧ xor (xor a (fstBit y)) (fstBit x) = c ∧
        xor (xor b (sndBit y)) (sndBit x) = d then (1 : ℕ) else 0) =
          if (a,b) = (c,d) then 3 else 2 := by
  decide +kernel

theorem nine :
    ∀ a b c : Bool, 2 ≤ ∑ y : Fin 4, ∑ x : Fin 4,
      if x ≠ 0 ∧ y ≠ 0 ∧ c ≠ outcome a b x y then (1 : ℕ) else 0 := by
  decide +kernel

theorem local_error (f : Mask q → Bool) {S : Mask q} {i j : Fin q}
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (w : Word q) :
    2 ≤ ∑ y : Fin 4, ∑ x : Fin 4, productErr f S (replaceTwo w i j x y) := by
  let v := replaceTwo w i j 1 1
  apply (nine (parity S (A v)) (parity S (B v)) (f (C v))).trans
  refine sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
  split
  next h =>
    obtain ⟨hx, hy, ht⟩ := h
    have hc : C (replaceTwo w i j x y) = C v := by
      ext k
      by_cases hk : k = i
      · subst k; simp [v, replaceTwo, hx]
      · by_cases hl : k = j
        · subst k; simp [v, replaceTwo, Function.update_of_ne hne.symm, hy]
        · simp [v, replaceTwo, Function.update_of_ne hk, Function.update_of_ne hl]
    unfold productErr A B
    rw [hc, parity_two hi hj hne _ fstBit (by decide), parity_two hi hj hne _ sndBit (by decide)]
    exact le_of_eq (mark_of ht).symm
  next => exact Nat.zero_le _

theorem at_most_one (f : Mask q → Bool) (S : Mask q)
    (h : 8 * (∑ w, productErr f S w) < 4 ^ q) : S.card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hn
  have ht := sum_le_sum (s := univ) fun w _ => local_error f hi hj hn w
  unfold replaceTwo at ht
  rw [sum_update j (fun w => ∑ x : Fin 4, productErr f S (Function.update w i x)),
    sum_update i, sum_const, card_univ, word_card, smul_eq_mul, smul_eq_mul,
    smul_eq_mul] at ht
  omega

theorem parity_small {S : Mask q} (h : S.card ≤ 1) :
    (∀ a, parity S a = false) ∨ ∃ i, ∀ a, parity S a = decide (i ∈ a) := by
  by_cases he : S = ∅
  · left; intro a; norm_num [parity, ψ, he]
  · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr he
    have hs : S = {i} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr hi)
      intro j hj
      have hl := card_le_one.mp h
      exact mem_singleton.mpr (@hl j hj i hi)
    refine Or.inr ⟨i, fun a => ?_⟩
    subst S
    unfold parity
    rw [psi_symm, psi_single]
    by_cases ha : i ∈ a <;> norm_num [ha]

theorem stability (f : Mask q → Bool) (h : 24 * (∑ w, bad f w) < 4 ^ q) :
    ∃ g : Mask q → Bool, ((∀ a, g a = false) ∨ ∃ i, ∀ a, g a = decide (i ∈ a)) ∧
      2 ^ q * (∑ a, mark (f a ≠ g a)) ≤ ∑ w, bad f w ∧
      (∑ w, mark (f (C w) ≠ g (C w))) ≤ 3 * ∑ w, bad f w := by
  obtain ⟨S, hs, hp⟩ := product_bound f
  have hg := parity_small (at_most_one f S (by omega))
  have he (w : Word q) : parity S (C w) = (parity S (A w) && parity S (B w)) := by
    rcases hg with hz | ⟨i, hi⟩
    · simp [hz]
    · rw [C_eq, hi, hi, hi]
      by_cases ha : i ∈ A w <;> by_cases hb : i ∈ B w <;> simp [ha,hb]
  refine ⟨parity S, hg, hs, ?_⟩
  simp_rw [he]
  exact hp

end KahnDisproof.Tests
