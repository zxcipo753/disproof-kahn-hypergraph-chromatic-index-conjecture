module

public import KahnDisproof.Basic

@[expose] public section

/-!
Lemma 2.1. The one-permutation count follows by exchanging a fresh
position with a free position. For the simultaneous estimate allow the
exchange with every position, including a prescribed one. This gives an
inequality and avoids division by a falling factorial. The central binomial
coefficient supplies the elementary constant four in the union bound.
-/

noncomputable section
open Finset

namespace KahnDisproof.Escape

open Equiv

/-- An elementary substitute for the usual exponential binomial estimate. -/
theorem factorial_bound (u : ℕ) : u ^ u ≤ 4 ^ u * u.factorial := by
  have h (k : ℕ) : u ^ k * u.factorial ≤ (u + k).factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, show u + k.succ = (u + k).succ by omega, Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  have hc : (u + u).choose u ≤ 2 ^ (u + u) := by
    rw [← Nat.sum_range_choose]
    exact single_le_sum (f := fun k => (u + u).choose k) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega))
  have ht := Nat.choose_mul_factorial_mul_factorial (show u ≤ u + u by omega)
  rw [Nat.add_sub_cancel_left] at ht
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos u)
  calc
    _ ≤ (u + u).factorial := h u
    _ = (u + u).choose u * u.factorial * u.factorial := ht.symm
    _ ≤ _ := by
      rw [show 4 ^ u = 2 ^ (u + u) by rw [pow_add, ← mul_pow]; rfl]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)

theorem choose_bound (m u : ℕ) (hu : u ≤ m) :
    m.choose u * u ^ u ≤ (4 * m) ^ u := by
  have h (k : ℕ) (hk : k ≤ m) : m.factorial ≤ m ^ k * (m - k).factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := ih (by omega)
      rw [show m - k = (m - (k + 1)) + 1 by omega, Nat.factorial_succ] at he
      rw [pow_succ, mul_assoc]
      exact he.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
  have hl : m.choose u * u.factorial ≤ m ^ u := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos (m - u))
    rw [Nat.choose_mul_factorial_mul_factorial hu]
    exact h u hu
  calc
    _ ≤ m.choose u * (4 ^ u * u.factorial) := Nat.mul_le_mul_left _ (factorial_bound u)
    _ = 4 ^ u * (m.choose u * u.factorial) := by ring
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hl

theorem entropy (n u : ℕ) (hu : 1 ≤ u) (hn : 2 * u ≤ n) :
    2 ^ u * n.choose u * (16 * u).choose u * u ^ (15 * u) ≤ n ^ (15 * u) := by
  have h := choose_bound (16 * u) u (by omega)
  rw [show 4 * (16 * u) = 64 * u by ring, mul_pow] at h
  have h' := Nat.le_of_mul_le_mul_right h (pow_pos hu u)
  have hm : 512 * u ^ 14 ≤ n ^ 14 := by
    calc
      _ ≤ 2 ^ 14 * u ^ 14 := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * u) ^ 14 := (mul_pow ..).symm
      _ ≤ _ := Nat.pow_le_pow_left hn _
  calc
    _ = 2 ^ u * (n.choose u * u ^ u) * (16 * u).choose u * (u ^ 14) ^ u := by
      rw [← pow_mul, show 15 * u = u + 14 * u by omega, pow_add]; ring
    _ ≤ 2 ^ u * (4 * n) ^ u * 64 ^ u * (u ^ 14) ^ u :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (choose_bound n u (by omega))) h')
    _ = (n * (512 * u ^ 14)) ^ u := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      congr 1
      ring
    _ ≤ (n * n ^ 14) ^ u := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hm) _
    _ = _ := by rw [← pow_succ', pow_mul]

variable {X : Type} [DecidableEq X]

abbrev Tuple (X : Type) := Fin 16 → Perm X

theorem tuple_card [Fintype X] :
    Fintype.card (Tuple X) = (Fintype.card X).factorial ^ 16 := by
  rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]

/-- The exact single-permutation marginal. Swapping the newly prescribed
position with a free position leaves every previous prescription unchanged. -/
def mapsInto (U A : Finset X) (σ : Perm X) : Prop := ∀ j ∈ A, σ j ∈ U

def exchange (x y : X) : Perm (Perm X) where
  toFun σ := (swap x y).trans σ
  invFun σ := (swap x y).trans σ
  left_inv σ := by ext; simp
  right_inv σ := by ext; simp

theorem exchange_iff (U A : Finset X) {x y : X} (hx : x ∉ A) (hy : y ∉ A) (σ : Perm X) :
    mapsInto U (insert x A) σ ↔
      mapsInto U A (exchange x y σ) ∧ exchange x y σ y ∈ U := by
  have he (j : X) (hj : j ∈ A) : exchange x y σ j = σ j := by
    have h₁ : j ≠ x := by rintro rfl; exact hx hj
    have h₂ : j ≠ y := by rintro rfl; exact hy hj
    simp [exchange, swap_apply_of_ne_of_ne h₁ h₂]
  have hyx : exchange x y σ y = σ x := by simp [exchange]
  rw [hyx]
  constructor
  · intro h
    exact ⟨fun j hj => (he j hj).symm ▸ h j (mem_insert_of_mem hj), h _ (mem_insert_self ..)⟩
  · rintro ⟨h,hx'⟩ j hj
    rcases mem_insert.mp hj with rfl | hA
    · exact hx'
    · rw [← he j hA]; exact h j hA

theorem remaining [Fintype X] (U A : Finset X) (σ : Perm X) :
    (∑ y ∈ univ \ A, mark (mapsInto U A σ ∧ σ y ∈ U)) =
      mark (mapsInto U A σ) * (U.card - A.card) := by
  by_cases h : mapsInto U A σ
  · have he : (∑ y ∈ A, mark (σ y ∈ U)) = A.card := by
      calc
        _ = ∑ _y ∈ A, 1 := sum_congr rfl fun y hy => mark_of (h y hy)
        _ = _ := by simp
    have ht := sum_sdiff (f := fun y => mark (σ y ∈ U)) (subset_univ A)
    rw [he, Equiv.sum_comp σ (fun y => mark (y ∈ U)), mark_mem_sum] at ht
    simp only [h, true_and, mark_true, one_mul]
    omega
  · simp [h]

theorem sample_step [Fintype X] (U A : Finset X) (x : X) (hx : x ∉ A) :
    (∑ σ, mark (mapsInto U (insert x A) σ)) * (Fintype.card X - A.card) =
      (∑ σ, mark (mapsInto U A σ)) * (U.card - A.card) := by
  calc
    _ = ∑ _y ∈ univ \ A, ∑ σ, mark (mapsInto U (insert x A) σ) := by
      rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ A), card_univ, mul_comm]
    _ = ∑ y ∈ univ \ A, ∑ σ, mark (mapsInto U A σ ∧ σ y ∈ U) := by
      refine sum_congr rfl fun y hy => ?_
      rw [← Equiv.sum_comp (exchange x y) (fun σ => mark (mapsInto U A σ ∧ σ y ∈ U))]
      exact sum_congr rfl fun σ _ => mark_congr (exchange_iff U A hx (mem_sdiff.mp hy).2 σ)
    _ = _ := by rw [sum_comm, sum_mul]; exact sum_congr rfl fun σ _ => remaining U A σ

theorem permutation_count [Fintype X] (U A : Finset X) :
    ∑ σ, mark (mapsInto U A σ) =
      U.card.descFactorial A.card * (Fintype.card X - A.card).factorial := by
  induction A using Finset.induction_on with
  | empty => simp [mapsInto, Fintype.card_perm]
  | @insert x A hx ih =>
    have ha := card_le_univ (insert x A)
    rw [card_insert_of_notMem hx] at ha
    have hn : 0 < Fintype.card X - A.card := by omega
    apply mul_right_cancel₀ hn.ne'
    rw [sample_step U A x hx, ih, card_insert_of_notMem hx, Nat.descFactorial_succ]
    have ht : (Fintype.card X - A.card).factorial =
          (Fintype.card X - A.card) * (Fintype.card X - (A.card + 1)).factorial := by
        have he := Nat.factorial_succ (Fintype.card X - (A.card + 1))
        rw [show Fintype.card X - (A.card + 1) + 1 = Fintype.card X - A.card by omega] at he
        exact he
    rw [ht]
    ring

def switch (s : Fin 16) (x y : X) : Perm (Tuple X) where
  toFun π t := if t = s then (swap x y).trans (π t) else π t
  invFun π t := if t = s then (swap x y).trans (π t) else π t
  left_inv π := by funext t; ext a; by_cases h : t = s <;> simp [h]
  right_inv π := by funext t; ext a; by_cases h : t = s <;> simp [h]

def fixed (U : Finset X) (T : Finset (Fin 16 × X)) (π : Tuple X) : Prop :=
  ∀ p ∈ T, π p.1 p.2 ∈ U

theorem switch_bound (U : Finset X) (T : Finset (Fin 16 × X))
    (s : Fin 16) (x y : X) (hx : (s, x) ∉ T) (π : Tuple X) :
    mark (fixed U (insert (s, x) T) π) ≤
      mark (fixed U T (switch s x y π) ∧ switch s x y π s y ∈ U) := by
  by_cases h : fixed U (insert (s, x) T) π
  · have h₀ : π s x ∈ U := h _ (mem_insert_self ..)
    apply (mark_le _).trans
    apply le_of_eq
    symm
    apply mark_of
    refine ⟨?_, by simpa [switch] using h₀⟩
    rintro ⟨t, z⟩ hz
    have ht : π t z ∈ U := h _ (mem_insert_of_mem hz)
    by_cases he : t = s
    · subst t
      have hzx : z ≠ x := by rintro rfl; exact hx hz
      by_cases hzy : z = y
      · subst z; simpa [switch] using h₀
      · simpa [switch, swap_apply_of_ne_of_ne hzx hzy] using ht
    · simpa [switch, he] using ht
  · rw [mark_not h]; exact Nat.zero_le _

theorem fixed_step [Fintype X] (U : Finset X) (T : Finset (Fin 16 × X))
    (s : Fin 16) (x : X) (hx : (s, x) ∉ T) :
    (∑ π, mark (fixed U (insert (s, x) T) π)) * Fintype.card X ≤
      (∑ π, mark (fixed U T π)) * U.card := by
  calc
    _ = ∑ _y : X, ∑ π, mark (fixed U (insert (s, x) T) π) := by simp [mul_comm]
    _ ≤ ∑ y : X, ∑ π, mark (fixed U T π ∧ π s y ∈ U) := by
      refine sum_le_sum fun y _ => ?_
      rw [← Equiv.sum_comp (switch s x y) (fun π => mark (fixed U T π ∧ π s y ∈ U))]
      exact sum_le_sum fun π _ => switch_bound U T s x y hx π
    _ = _ := by
      rw [sum_comm, sum_mul]
      refine sum_congr rfl fun π _ => ?_
      simp_rw [mark_and, ← mul_sum]
      rw [Equiv.sum_comp (π s) (fun y => mark (y ∈ U)), mark_mem_sum]

theorem fixed_bound [Fintype X] (U : Finset X) (T : Finset (Fin 16 × X)) :
    (∑ π, mark (fixed U T π)) * Fintype.card X ^ T.card ≤
      Fintype.card (Tuple X) * U.card ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp [fixed]
  | @insert p T hp ih =>
    obtain ⟨s, x⟩ := p
    rw [card_insert_of_notMem hp, pow_succ', ← mul_assoc]
    calc
      _ ≤ _ := Nat.mul_le_mul_right _ (fixed_step U T s x hp)
      _ = ((∑ π, mark (fixed U T π)) * Fintype.card X ^ T.card) * U.card := by ring
      _ ≤ _ := by rw [pow_succ U.card, ← mul_assoc]; exact Nat.mul_le_mul_right _ ih

def exits (U : Finset X) (π : Tuple X) : ℕ :=
  ∑ s : Fin 16, (U.filter (fun j => π s j ∉ U)).card

theorem witness (U : Finset X) (π : Tuple X) (h : exits U π < U.card) :
    ∃ T ∈ (univ ×ˢ U : Finset (Fin 16 × X)).powersetCard (15 * U.card), fixed U T π := by
  let R : Finset (Fin 16 × X) := univ ×ˢ U
  let good := fun p : Fin 16 × X => π p.1 p.2 ∈ U
  have he : (R.filter (fun p => ¬ good p)).card = exits U π := by
    unfold exits
    simp only [← mark_sum, R, sum_product, good]
  have hc : (R.filter good).card + (R.filter (fun p => ¬ good p)).card = R.card := by
    rw [← mark_sum, ← mark_sum, ← sum_add_distrib]
    simp only [mark_compl, sum_const, smul_eq_mul, mul_one]
  have hr : R.card = 16 * U.card := by simp [R]
  obtain ⟨T, ht, hd⟩ := Finset.exists_subset_card_eq
    (s := R.filter good) (show 15 * U.card ≤ (R.filter good).card by omega)
  exact ⟨T, mem_powersetCard.mpr ⟨ht.trans (filter_subset _ _), hd⟩,
    fun _ hp => (mem_filter.mp (ht hp)).2⟩

theorem fixed_size [Fintype X] (u : ℕ) (hu : 1 ≤ u) (hn : 2 * u ≤ Fintype.card X) :
    (∑ U ∈ (univ : Finset X).powersetCard u,
      ∑ π, mark (exits U π < u)) * 2 ^ u ≤ Fintype.card (Tuple X) := by
  let n := Fintype.card X
  let N := Fintype.card (Tuple X)
  have each (U : Finset X) (hU : U ∈ (univ : Finset X).powersetCard u) :
      (∑ π, mark (exits U π < u)) * n ^ (15 * u) ≤
        (16 * u).choose u * (N * u ^ (15 * u)) := by
    have he := (mem_powersetCard.mp hU).2
    let L := (univ ×ˢ U : Finset (Fin 16 × X)).powersetCard (15 * u)
    have hl : L.card = (16 * u).choose u := by
      simp only [L, card_powersetCard, card_product, card_univ, Fintype.card_fin, he]
      rw [← Nat.choose_symm (show u ≤ 16 * u by omega), show 16 * u - u = 15 * u by omega]
    calc
      _ ≤ (∑ π, ∑ T ∈ L, mark (fixed U T π)) * n ^ (15 * u) := by
        apply Nat.mul_le_mul_right
        refine sum_le_sum fun π _ => ?_
        by_cases h : exits U π < u
        · obtain ⟨T, ht, hh⟩ := witness U π (by omega)
          rw [he] at ht
          exact (mark_le _).trans ((le_of_eq (mark_of hh).symm).trans
            (single_le_sum (f := fun T => mark (fixed U T π)) (fun _ _ => Nat.zero_le _) ht))
        · rw [mark_not h]; exact Nat.zero_le _
      _ ≤ ∑ _T ∈ L, N * u ^ (15 * u) := by
        rw [sum_comm, sum_mul]
        refine sum_le_sum fun T ht => ?_
        simpa only [(mem_powersetCard.mp ht).2, he] using fixed_bound U T
      _ = _ := by rw [sum_const, smul_eq_mul, hl]
  have all := sum_le_sum (s := (univ : Finset X).powersetCard u) each
  rw [← sum_mul, sum_const, smul_eq_mul, card_powersetCard, card_univ] at all
  have hp : 0 < n := by unfold n; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp (15 * u))
  rw [mul_right_comm]
  apply (Nat.mul_le_mul_right _ all).trans
  have hb := Nat.mul_le_mul_left N (entropy n u hu hn)
  change _ ≤ N * n ^ (15 * u)
  change n.choose u * _ * 2 ^ u ≤ _
  convert hb using 1; ring

theorem geometric (k N : ℕ) (f : ℕ → ℕ)
    (h : ∀ u, 1 ≤ u → u ≤ k → f u * 2 ^ u ≤ N) :
    (∑ i ∈ range k, f (i+1)) * 2 ^ k + N ≤ N * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := ih fun u hu hk => h u hu (by omega)
    have h₂ := h (k+1) (by omega) le_rfl
    rw [sum_range_succ, add_mul, pow_succ]
    rw [pow_succ] at h₂
    nlinarith only [h₁, h₂]

theorem exists_tuple (X : Type) [Fintype X] [DecidableEq X] :
    ∃ π : Tuple X, ∀ U : Finset X, 1 ≤ U.card → 2 * U.card ≤ Fintype.card X →
      U.card ≤ exits U π := by
  let k := Fintype.card X / 2
  let N := Fintype.card (Tuple X)
  let f := fun u => ∑ U ∈ (univ : Finset X).powersetCard u, ∑ π, mark (exits U π < u)
  have h := geometric k N f fun u hu hk => fixed_size u hu (by unfold k at hk; omega)
  by_contra! he
  have hn : N ≤ ∑ i ∈ range k, f (i+1) := by
    let cost := fun (π : Tuple X) i =>
      ∑ U ∈ (univ : Finset X).powersetCard (i+1), mark (exits U π < i+1)
    have hi (π : Tuple X) : 1 ≤ ∑ i ∈ range k, cost π i := by
      obtain ⟨U, hu, hs, hd⟩ := he π
      have hi : U.card - 1 ∈ range k := mem_range.mpr (by unfold k; omega)
      apply le_trans _ (single_le_sum (f := cost π) (fun _ _ => Nat.zero_le _) hi)
      unfold cost
      rw [Nat.sub_add_cancel hu]
      have hU : U ∈ (univ : Finset X).powersetCard U.card :=
        mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
      apply le_trans (le_of_eq (mark_of hd).symm)
      exact single_le_sum (f := fun T => mark (exits T π < U.card)) (fun _ _ => Nat.zero_le _) hU
    have ht := sum_le_sum (s := univ) fun π _ => hi π
    rw [sum_comm] at ht
    simp only [sum_const, smul_eq_mul, mul_one, card_univ, cost] at ht
    exact ht.trans (le_of_eq (sum_congr rfl fun i _ => sum_comm))
  have hp : 0 < N := Fintype.card_pos
  have hb := Nat.mul_le_mul_right (2 ^ k) hn
  omega

theorem escape (n : ℕ) (_hn : 1 ≤ n) :
    ∃ π : Fin 16 → Equiv.Perm (Fin n), ∀ U : Finset (Fin n),
      1 ≤ U.card → 2 * U.card ≤ n →
      U.card ≤ ∑ s : Fin 16, (U.filter (fun j => π s j ∉ U)).card := by
  simpa only [Fintype.card_fin, exits] using exists_tuple (Fin n)

end KahnDisproof.Escape
