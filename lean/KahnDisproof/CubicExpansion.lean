module

public import KahnDisproof.CubicWires

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Cubic

open Ports

variable {n : ℕ} (π : Net n)

def Escapes : Prop :=
  ∀ A : Finset (Fin n), 1 ≤ A.card → 2*A.card ≤ Fintype.card (Fin n) →
    A.card ≤ Escape.exits A π

def loss (B : Finset (X n)) (j : Fin n) :=
  ∑ p : Pos, ∑ k : Bool, mark ((j,p) ∈ B ∧ perm π (some k) (j,p) ∉ B)

theorem closed {B : Finset (X n)} {j : Fin n} (hj : loss π B j = 0)
    {p : Pos} (hp : (j,p) ∈ B) (k : Bool) : perm π (some k) (j,p) ∈ B := by
  unfold loss at hj
  have h1 : (∑ k : Bool, mark ((j,p) ∈ B ∧ perm π (some k) (j,p) ∉ B)) = 0 :=
    (sum_eq_zero_iff.mp hj) p (mem_univ p)
  have h : mark ((j,p) ∈ B ∧ perm π (some k) (j,p) ∉ B) = 0 :=
    (sum_eq_zero_iff.mp h1) k (mem_univ k)
  by_contra hn
  rw [mark_of (And.intro hp hn)] at h
  exact Nat.one_ne_zero h

theorem same_cell {B : Finset (X n)} {j : Fin n} (hj : loss π B j = 0)
    (p : Pos) : (j,p) ∈ B ↔ (j,none) ∈ B := by
  rcases p with _ | ⟨c,t⟩
  · rfl
  let f := fun t : Fin 17 => mark ((j,some (c,t)) ∈ B)
  have step (u) : f u ≤ f (prev u) := by
    by_cases h : (j,some (c,u)) ∈ B
    · have h' := closed π hj h c
      rw [along] at h'
      unfold f; rw [mark_of h,mark_of h']
    · unfold f; rw [mark_not h]; exact Nat.zero_le _
  let e : Equiv.Perm (Fin 17) := ⟨prev,advance,next_prev,prev_next⟩
  have eq (u) : f u = f (prev u) :=
    (sum_eq_sum_iff_of_le (s := univ) (fun i _ => step i)).mp
      (Equiv.sum_comp e f).symm u (mem_univ _)
  have ht : f t = f 0 := by
    induction t using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [eq i.succ,← next_cast,prev_next]; exact ih
  have h₀ : (j,some (c,0)) ∈ B ↔ (j,none) ∈ B := by
    constructor
    · intro h; simpa only [testIn] using closed π hj h (!c)
    · intro h; simpa only [testOut] using closed π hj h (!c)
  rw [← h₀]
  unfold f at ht
  by_cases ht' : (j,some (c,t)) ∈ B <;> by_cases hz : (j,some (c,0)) ∈ B <;>
    simp [ht',hz] at ht ⊢

set_option maxHeartbeats 800000 in
theorem cell_bound (hex : Escapes π) (B : Finset (X n)) (hB : 2*B.card ≤ 35*n) :
    B.card ≤ 595 * ∑ j, loss π B j := by
  let A := univ.filter fun j => loss π B j = 0 ∧ (j,none) ∈ B
  let count := fun j => ∑ p : Pos, mark ((j,p) ∈ B)
  have all : ∑ j, count j = B.card := by
    rw [← mark_mem_sum B,Fintype.sum_prod_type]
  have full (j) (hj : j ∈ A) : count j = 35 := by
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hj).2
    have h (p : Pos) := mark_of ((same_cell π h₁ p).mpr h₂)
    simp only [count,h,sum_const,card_univ,pos_card,smul_eq_mul,mul_one]
  have ha : 35 * A.card ≤ B.card := by
    rw [← all,← mark_mem_sum A,mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ A
    · rw [mark_of hj,full j hj,mul_one]
    · rw [mark_not hj,mul_zero]; exact Nat.zero_le _
  have hi : B.card ≤ 35 * (A.card + ∑ j, loss π B j) := by
    rw [← all,← mark_mem_sum A,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : loss π B j = 0
    · by_cases ho : (j,none) ∈ B
      · have hh : j ∈ A := mem_filter.mpr ⟨mem_univ _,hj,ho⟩
        rw [mark_of hh,full j hh,hj]; decide
      have h (p : Pos) : (j,p) ∉ B := fun h => ho ((same_cell π hj p).mp h)
      simp [count,h]
    · have h := sum_le_sum (s := univ) fun p _ => mark_le ((j,p) ∈ B)
      rw [sum_const,card_univ,pos_card,smul_eq_mul,mul_one] at h
      exact h.trans (by omega)
  have arc (s : Fin 16) :
      (A.filter (fun j => π s j ∉ A)).card ≤ ∑ j, loss π B j := by
    rw [← Equiv.sum_comp (π s) (loss π B),← mark_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun i _ _ => Nat.zero_le (loss π B (π s i))))
    refine sum_le_sum fun j hj => ?_
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hj).2
    have hm := (same_cell π h₁ (some (true,s.succ))).mpr h₂
    have hh := closed π h₁ hm (!true)
    rw [across] at hh
    by_cases hx : loss π B (π s j) = 0
    · have hy : π s j ∈ A :=
        mem_filter.mpr ⟨mem_univ _,hx,(same_cell π hx _).mp hh⟩
      simp [hy]
    exact (mark_le _).trans (by omega)
  have hc : A.card ≤ 16 * ∑ j, loss π B j := by
    by_cases h : 1 ≤ A.card
    · apply (hex A h (by rw [Fintype.card_fin]; omega)).trans
      apply (sum_le_sum (s := univ) fun s _ => arc s).trans
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    · omega
  omega

theorem payment (B C : Finset (X n)) (sub : B ⊆ C) (f : Equiv.Perm (X n))
    (h : (∀ x ∈ B, f x ∈ C) ∨ (∀ x ∈ B, f.symm x ∈ C)) :
    B.card + (∑ x, mark (x ∈ B ∧ f x ∉ B)) ≤ C.card := by
  rcases h with h | h
  · have he := Equiv.sum_comp f (fun x => mark (x ∈ B))
    have he' := Equiv.sum_comp f (fun x => mark (x ∈ C))
    rw [← mark_mem_sum B,← mark_mem_sum C,← he,← he',← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    by_cases hy : f x ∈ B
    · simp [hy,sub hy]
    by_cases hx : x ∈ B
    · simp [hx,hy,h x hx]
    · simp [hx,hy]
  · have he := Equiv.sum_comp f (fun x => mark (x ∈ B))
    have bal (x : X n) : mark (x ∈ B) + mark (f x ∈ B ∧ x ∉ B) =
        mark (f x ∈ B) + mark (x ∈ B ∧ f x ∉ B) := by
      by_cases hx : x ∈ B <;> by_cases hy : f x ∈ B <;> simp [hx,hy]
    rw [← mark_mem_sum B,← mark_mem_sum C,← he,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← bal]
    by_cases hx : x ∈ B
    · simp [hx,sub hx]
    by_cases hy : f x ∈ B
    · have hh : x ∈ C := by simpa using h (f x) hy
      simp [hx,hy,hh]
    · simp [hx,hy]

theorem expand (hex : Escapes π) (s : Fin 2) (B : Finset (Fin (35*n)))
    (hb : 2*B.card ≤ 35*n) :
    3781 * B.card ≤ 3780 * (univ.filter (fun y =>
      ∃ x ∈ B, (graph π).Adj (s,x) (1-s,y))).card := by
  let C := univ.filter (fun y => ∃ x ∈ B, (graph π).Adj (s,x) (1-s,y))
  let A := B.map (encode n).symm.toEmbedding
  let T := C.map (encode n).symm.toEmbedding
  have mem (S : Finset (Fin (35*n))) (x : X n) :
      x ∈ S.map (encode n).symm.toEmbedding ↔ encode n x ∈ S := by
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      simpa using hi
    · intro hx
      exact mem_map.mpr ⟨_,hx,(encode n).symm_apply_apply x⟩
  have move (i : Slot) :
      ((∀ x ∈ A, perm π i x ∈ T) ∨ (∀ x ∈ A, (perm π i).symm x ∈ T)) := by
    have move' (x y : X n) (hx : x ∈ A)
        (he : (graph π).Adj (s,encode n x) (1-s,encode n y)) : y ∈ T :=
      (mem C y).mpr (mem_filter.mpr ⟨mem_univ _,_,(mem B x).mp hx,he⟩)
    fin_cases s
    · exact .inl fun x hx => move' x _ hx (edge π x i)
    · exact .inr fun x hx => move' x _ hx (reverse_edge π x i)
  have sub : A ⊆ T := by
    rcases move none with h | h <;> exact fun _ hx => h _ hx
  have pay := sum_le_sum (s := univ) fun k _ =>
    payment A T sub (perm π (some k)) (move (some k))
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_bool,
    sum_const,smul_eq_mul,card_univ,Fintype.card_bool,sum_comm,Fintype.sum_prod_type] at pay
  have ha : A.card = B.card := card_map _
  have ht : T.card = C.card := card_map _
  change 2 * A.card + (∑ j, loss π A j) ≤ 2 * T.card at pay
  change 3781 * B.card ≤ 3780 * C.card
  have hh := cell_bound π hex A (by omega)
  have hh' := card_le_card sub
  omega

end KahnDisproof.Cubic
