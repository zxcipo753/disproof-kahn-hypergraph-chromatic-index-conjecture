module

public import KahnDisproof.Rademacher
public import KahnDisproof.FiniteDraw

@[expose] public section

/-!
A reversible swap on the middle layer gives both hypergeometric moments.
The up and down transition counts are kept unnormalized.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Cubic

abbrev U (b : ℕ) := Fin (2*b)
abbrev Half (b : ℕ) := ↥((univ : Finset (U b)).powersetCard b)

variable {b : ℕ}

theorem half_card (b : ℕ) : Fintype.card (Half b) = Nat.choose (2*b) b := by
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

theorem half_pos (b : ℕ) : 0 < (Fintype.card (Half b) : ℝ) := by
  rw [half_card]
  exact_mod_cast Nat.choose_pos (show b ≤ 2*b by omega)

theorem size (S : Half b) : S.val.card = b := (mem_powersetCard.mp S.property).2

def other (S : Half b) : Half b :=
  ⟨S.valᶜ,mem_powersetCard.mpr ⟨subset_univ _,by rw [card_compl,Fintype.card_fin,size]; omega⟩⟩

def flipHalf (b : ℕ) : Equiv.Perm (Half b) :=
  ⟨other,other,fun _ => Subtype.ext (compl_compl _),fun _ => Subtype.ext (compl_compl _)⟩

def hit (P : Finset (U b)) (S : Half b) : ℝ := ↑(P ∩ S.val).card

def delta (P : Finset (U b)) (S : Half b) := 2 * hit P S - P.card

theorem hits (P S : Finset (U b)) :
    (∑ i ∈ P, (mark (i ∈ S) : ℝ)) = (↑(P ∩ S).card : ℝ) := by
  rw [← Nat.cast_sum,mark_sum,show P.filter (fun i => i ∈ S) = P ∩ S by ext; simp]

theorem hit_other (P : Finset (U b)) (S : Half b) :
    hit P S + hit P (other S) = P.card := by
  unfold hit
  rw [← hits,← hits,← sum_add_distrib]
  have he (i : U b) : (mark (i ∈ S.val) : ℝ) + mark (i ∈ (other S).val) = 1 := by
    simp only [other,mem_compl,← Nat.cast_add,mark_compl,Nat.cast_one]
  simp only [he,sum_const,nsmul_eq_mul,mul_one]

def changeSet (i j : U b) (S : Half b) : Half b :=
  ⟨S.val.map (Equiv.swap i j).toEmbedding,
    mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,size]⟩⟩

theorem change_mem (i j x : U b) (S : Half b) :
    x ∈ (changeSet i j S).val ↔ Equiv.swap i j x ∈ S.val := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    simpa only [Equiv.toEmbedding_apply,Equiv.swap_apply_self] using hy
  · intro h
    exact mem_map.mpr ⟨_,h,Equiv.swap_apply_self _ _ _⟩

def swapHalf (i j : U b) : Equiv.Perm (Half b) :=
  let h : Function.Involutive (changeSet i j) := by
    intro S
    apply Subtype.ext
    ext x
    rw [change_mem,change_mem,Equiv.swap_apply_self]
  ⟨changeSet i j,changeSet i j,h,h⟩

variable (P : Finset (U b))

theorem up_step {i j : U b} (hi : i ∈ P) (hj : j ∈ Pᶜ) (S : Half b)
    (h : i ∉ S.val ∧ j ∈ S.val) :
    delta P (changeSet i j S) = delta P S + 2 := by
  have he : P ∩ (changeSet i j S).val = insert i (P ∩ S.val) := by
    ext x
    rw [mem_inter,change_mem,mem_insert,mem_inter]
    by_cases hx : x = i
    · subst x; simp [hi,h.2]
    by_cases hy : x = j
    · subst x; simp [mem_compl.mp hj,hx]
    rw [Equiv.swap_apply_of_ne_of_ne hx hy]
    simp [hx]
  unfold delta hit
  rw [he,card_insert_of_notMem (by simp [h.1])]
  push_cast
  ring

set_option maxHeartbeats 800000 in
theorem flux (f : ℝ → ℝ) :
    (∑ S, ((P.card : ℝ) - hit P S) * (b - hit P S) * f (delta P S + 1)) =
    ∑ S, hit P S * ((b : ℝ) - P.card + hit P S) * f (delta P S - 1) := by
  let step := fun i j (S : Half b) =>
    (mark (i ∉ S.val) : ℝ) * mark (j ∈ S.val) * f (delta P S + 1)
  let back := fun i j (S : Half b) =>
    (mark (i ∈ S.val) : ℝ) * mark (j ∉ S.val) * f (delta P S - 1)
  have each (i) (hi : i ∈ P) (j) (hj : j ∈ Pᶜ) :
      ∑ S, step i j S = ∑ S, back i j S := by
    rw [← Equiv.sum_comp (swapHalf i j) (back i j)]
    refine sum_congr rfl fun S _ => ?_
    change step i j S = back i j (changeSet i j S)
    unfold step back
    rw [change_mem,change_mem,Equiv.swap_apply_left,Equiv.swap_apply_right]
    by_cases h : i ∈ S.val
    · simp [h]
    by_cases h' : j ∈ S.val
    · rw [up_step P hi hj S ⟨h,h'⟩,show delta P S + 2 - 1 = delta P S + 1 by ring]
      simp [h,h']
    · simp [h']
  have total := sum_congr (rfl : P = P) fun i hi =>
    sum_congr (rfl : Pᶜ = Pᶜ) fun j hj => each i hi j hj
  have collect (g : U b → U b → Half b → ℝ) :
      (∑ i ∈ P, ∑ j ∈ Pᶜ, ∑ S, g i j S) = ∑ S, ∑ i ∈ P, ∑ j ∈ Pᶜ, g i j S :=
    sum_comm_cycle
  rw [collect,collect] at total
  have parts (S : Half b) :
      (∑ i ∈ P, (mark (i ∈ S.val) : ℝ)) = hit P S ∧
      (∑ i ∈ Pᶜ, (mark (i ∈ S.val) : ℝ)) = b - hit P S := by
    have he := sum_add_sum_compl P (fun i => (mark (i ∈ S.val) : ℝ))
    have hu : (∑ i, (mark (i ∈ S.val) : ℝ)) = b := by rw [← Nat.cast_sum,mark_mem_sum,size]
    rw [hu,hits] at he
    exact ⟨hits _ _,eq_sub_of_add_eq' he⟩
  have neg (T : Finset (U b)) (S : Half b) :
      (∑ i ∈ T, (mark (i ∉ S.val) : ℝ)) = T.card - ∑ i ∈ T, (mark (i ∈ S.val) : ℝ) := by
    rw [eq_sub_iff_add_eq',← sum_add_distrib]
    simp only [← Nat.cast_add,mark_compl,Nat.cast_one,sum_const,nsmul_eq_mul,mul_one]
  have hn (S : Half b) : (∑ i ∈ Pᶜ, (mark (i ∉ S.val) : ℝ)) = (b : ℝ) - P.card + hit P S := by
    rw [neg,(parts S).2,card_compl,Fintype.card_fin,Nat.cast_sub
      (by simpa only [Fintype.card_fin] using card_le_univ P)]
    push_cast
    ring
  have hp (S : Half b) : (∑ i ∈ P, (mark (i ∉ S.val) : ℝ)) = P.card - hit P S := by
    rw [neg,(parts S).1]
  simpa only [step,back,← sum_mul,← mul_sum,hn,hp,fun S => (parts S).1,
    fun S => (parts S).2] using total

end KahnDisproof.Cubic
