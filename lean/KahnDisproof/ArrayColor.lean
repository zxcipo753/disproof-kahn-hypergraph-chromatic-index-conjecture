module

public import KahnDisproof.Factor

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Replacement

variable {r D u m b a : ℕ}

abbrev Row (r : ℕ) := Option (Fin r)
abbrev Entry (r : ℕ) := Fin 3 × Fin r × Row r

structure Layout (D u m b a r : ℕ) [NeZero r] (C : Finset (Fin a)) where
  cell : Row r → Row r → Finset (Fin a)
  size : ∀ i j, (cell i j).card = b * matrix D u m i j
  column : ∀ i j k, j ≠ k → Disjoint (cell i j) (cell i k)
  row : ∀ i k j, i ≠ k → Disjoint (cell i j) (cell k j)
  old : ∀ i, cell (some i) none ⊆ C

theorem arrange [NeZero r] (hu : u ≤ D) (hm : m ≤ D) (hr : D ≤ r * u)
    (ha : b * D ≤ a) (C : Finset (Fin a)) (hc : C.card = b * m) :
    Nonempty (Layout D u m b a r C) := by
  let A := fun i j : Row r => b * matrix D u m i j
  have h := regular hu hm hr
  have hh : Factor.Regular A (b * D) := by
    constructor
    · intro i; simp only [A,← mul_sum,h.1]
    · intro j; simp only [A,← mul_sum,h.2]
  obtain ⟨σ,hs⟩ := Factor.decompose _ _ hh
  let T := univ.filter (fun k => σ k none ≠ none)
  let e := Fin.castLEEmb ha
  have hT : (T.map e).card = C.card := by
    have he := hs none none
    change (∑ k, mark (σ k none = none)) = b * (D - m) at he
    have hc' : T.card + (∑ k, mark (σ k none = none)) = b * D := by
      unfold T
      rw [← mark_sum,add_comm,← sum_add_distrib]
      simp only [ne_eq,mark_compl,sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin]
    rw [card_map,hc]
    rw [he,Nat.mul_sub] at hc'
    have := Nat.mul_le_mul_left b hm
    omega
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_map_finset_eq _ _ hT
  let g := e.trans τ.toEmbedding
  let K := fun i j => (univ.filter (fun k => σ k i = j)).map g
  refine ⟨⟨K,?_,?_,?_,?_⟩⟩
  · intro i j
    unfold K; rw [card_map,← mark_sum,hs]
  · intro i j k hn
    refine disjoint_left.mpr fun {c} hj hk => ?_
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hj
    obtain ⟨y,hy,hyx⟩ := mem_map.mp hk
    obtain rfl := g.injective hyx
    exact hn ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  · intro i k j hn
    refine disjoint_left.mpr fun {c} hi hk => ?_
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    obtain ⟨y,hy,hyx⟩ := mem_map.mp hk
    have hxy := g.injective hyx
    subst y
    exact hn ((σ x).injective ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  · intro i c hmem
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hmem
    rw [← hτ]
    have ht : k ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _,fun he => ?_⟩
      exact (Option.some_ne_none i) ((σ k).injective ((mem_filter.mp hk).2.trans he.symm))
    exact mem_map.mpr ⟨e k,mem_map.mpr ⟨k,ht,rfl⟩,rfl⟩

def common (K : Entry r → Finset (Fin a)) :=
  univ.filter (fun c => ∀ j, ∃ i, c ∈ K (j,i,none))

theorem unique_use {X : Type} [Fintype X] (U : X → Finset (Fin a))
    (h : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (c : Fin a) :
    (∑ i, mark (c ∈ U i)) ≤ 1 := by
  apply (sum_at_most_one _).mpr
  intro i j hi hj
  by_contra hn
  exact disjoint_left.mp (h i j hn) hi hj

variable [NeZero r]

set_option maxHeartbeats 800000 in
/-- Sum the deficits at all three banks of columns. Only one bank is
needed to witness the absence of a common color. -/
theorem project (hu : u ≤ D) (hm : m ≤ D) (hr : D ≤ r * u)
    (Z : Fin r → Finset (Fin a)) (K : Entry r → Finset (Fin a))
    (hz : ∀ i, (Z i).card = b * group m u i)
    (hk : ∀ j i l, (K (j,i,l)).card = b * matrix D u m (some i) l)
    (column : ∀ j i l k, l ≠ k → Disjoint (K (j,i,l)) (K (j,i,k)))
    (row : ∀ j i k l, i ≠ k → Disjoint (K (j,i,l)) (K (j,k,l)))
    (center : ∀ j i l, Disjoint (Z l) (K (j,i,some l))) :
    b * m ≤ (common K).card + 3 * r * (a - b * D) := by
  let z := fun c => ∑ i, mark (c ∈ Z i)
  let y := fun c j => ∑ i, ∑ l, mark (c ∈ K (j,i,l))
  have col (c : Fin a) (j : Fin 3) : y c j ≤ r := by
    have h := sum_le_sum (s := univ) fun i _ =>
      unique_use (fun l => K (j,i,l)) (column j i) c
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using h
  have bank (c : Fin a) (j : Fin 3) :
      z c + y c j ≤ r + mark (∀ k, k = j → ∃ i, c ∈ K (k,i,none)) := by
    have one (l : Fin r) :
        mark (c ∈ Z l) + (∑ i, mark (c ∈ K (j,i,some l))) ≤ 1 := by
      by_cases h : c ∈ Z l
      · have hh (i : Fin r) : c ∉ K (j,i,some l) :=
          fun hc => disjoint_left.mp (center j i l) h hc
        simp [h,hh]
      · rw [mark_not h,zero_add]
        exact unique_use _ (fun i k hn => row j i k (some l) hn) _
    have h := sum_le_sum (s := univ) fun l _ => one l
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
    have old : (∑ i, mark (c ∈ K (j,i,none))) ≤
        mark (∀ k, k = j → ∃ i, c ∈ K (k,i,none)) := by
      by_cases he : ∃ i, c ∈ K (j,i,none)
      · rw [mark_of (show ∀ k, k = j → ∃ i, c ∈ K (k,i,none) by rintro k rfl; exact he)]
        exact unique_use _ (fun i k hn => row j i k none hn) _
      · push Not at he
        simp [he]
    unfold z y
    rw [sum_comm (f := fun i l => mark (c ∈ K (j,i,l))),Fintype.sum_option]
    omega
  have each (c : Fin a) : z c + (∑ j, y c j) ≤ 3 * r + mark (c ∈ common K) := by
    obtain ⟨j,hj⟩ : ∃ j, z c + y c j ≤ r + mark (c ∈ common K) := by
      by_cases he : c ∈ common K
      · rw [mark_of he]
        exact ⟨0,(bank c 0).trans (Nat.add_le_add_left (mark_le _) _)⟩
      · have hh : ¬ ∀ j, ∃ i, c ∈ K (j,i,none) := fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩)
        push Not at hh
        obtain ⟨j,hj⟩ := hh
        have hb := bank c j
        rw [mark_not (show ¬ (∀ k, k = j → ∃ i, c ∈ K (k,i,none)) by
          intro ht; obtain ⟨i,hi⟩ := ht j rfl; exact hj i hi)] at hb
        exact ⟨j,by omega⟩
    have hrest := sum_le_sum (s := univ.erase j) fun k _ => col c k
    rw [sum_const,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin,smul_eq_mul] at hrest
    rw [← add_sum_erase _ (y c) (mem_univ j)]
    omega
  have zsum : ∑ c, z c = b * m := by
    unfold z
    rw [sum_comm]
    simp only [mark_mem_sum,hz,← mul_sum,group_sum (hm.trans hr)]
  have ys (j : Fin 3) : ∑ c, y c j = r * (b * D) := by
    have one (i : Fin r) : (∑ c, ∑ l, mark (c ∈ K (j,i,l))) = b * D := by
      rw [sum_comm]
      simp only [mark_mem_sum,hk,← mul_sum,(regular hu hm hr).1]
    unfold y
    rw [sum_comm]
    simp only [one,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  have ysum : (∑ c, ∑ j, y c j) = 3 * (r * (b * D)) := by
    rw [sum_comm]
    simp only [ys,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  have hs := sum_le_sum (s := univ) fun c _ => each c
  rw [sum_add_distrib,sum_add_distrib,zsum,ysum,mark_mem_sum,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin] at hs
  rw [Nat.mul_sub]
  have ht : b * m + 3 * r * (b * D) ≤ 3 * r * a + (common K).card := by
    linarith only [hs]
  omega

end KahnDisproof.Replacement
