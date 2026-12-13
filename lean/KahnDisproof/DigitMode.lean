module

public import KahnDisproof.DigitDecode

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Digit

open Tests Ports Petersen

variable {q d m : ℕ} {a : Addr q d m}

theorem endpoint_cost (l : Lamp a) (c : End d m → ℕ) :
    (∑ x, mark (hits a x l) * c x) = c (low a l) + c (high a l) := by
  have he (x : End d m) : mark (hits a x l) =
      mark (x ∈ ({low a l,high a l} : Finset _)) := mark_congr (by simp [hits])
  simp_rw [he]
  have hn : low a l ∉ ({high a l} : Finset (End d m)) := by
    rw [mem_singleton]; exact separate a l
  rw [sum_on,sum_insert hn,sum_singleton]

theorem address_unique (S : Fin d → Mask m) (hs : ∀ j, (S j).card ≤ 1)
    (l t : Lamp a)
    (hl : ∀ x, hits a x l → ∀ j, output (S j) (x.1 j) = true)
    (ht : ∀ x, hits a x t → ∀ j, output (S j) (x.1 j) = true) :
    l.1.1 = t.1.1 := by
  apply a.injective
  funext j
  rcases parity_small (hs j) with hz | ⟨i,hi⟩
  · have h := hl _ (Or.inl rfl) j
    simp [output,hz] at h
  · have hit (w : Word m) (h : output (S j) w = true) : i ∈ C w := by
      simpa [output,hi,C_eq] using h
    have one (z : Lamp a) (h : ∀ x, hits a x z → ∀ j, output (S j) (x.1 j) = true) :
        i = a z.1.1 j :=
      unique_digit a z j _ (hit _ (h _ (Or.inl rfl) j)) (hit _ (h _ (Or.inr rfl) j))
    exact (one l hl).symm.trans (one t ht)

variable [NeZero d] {f : Atom a → ℕ}

theorem endpoint_bound (hf : feasible a f) (c : End d m → ℕ) :
    (∑ l, (c (low a l) + c (high a l)) * f (.inr l)) ≤ ∑ x, c x := by
  simp_rw [← endpoint_cost,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have he := hf (ep a x)
  rw [ep_load] at he
  have hh (l : Lamp a) : mark (hits a x l) * c x * f (.inr l) =
      c x * (mark (hits a x l) * f (.inr l)) := by ring
  simp_rw [hh,← mul_sum]
  exact (Nat.mul_le_mul_left (c x)
    (show (∑ l, mark (hits a x l) * f (.inr l)) ≤ 1 by omega)).trans_eq (mul_one _)

theorem mode_bound (hq : 1 ≤ q) (hf : feasible a f) :
    ∃ i : Fin q, (∑ l, mark (l.1.1 ≠ i) * f (.inr l)) ≤ 410 * holes a f := by
  obtain ⟨c,S,hc,hs,ha⟩ := advice hf
  let i₀ : Fin q := ⟨0,hq⟩
  by_cases small : ∀ j, (S j).card ≤ 1
  · let intact := fun l => f (.inr l) ≠ 0 ∧ c (low a l) + c (high a l) = 0
    have ok (l : Lamp a) (hl : intact l) (x) (hx : hits a x l) :
        ∀ j, output (S j) (x.1 j) = true := by
      apply ha _ hl.1 _ hx
      rcases hx with rfl | rfl
      · exact (zeros hl.2).1
      · exact (zeros hl.2).2
    obtain ⟨i,hi⟩ : ∃ i, ∀ l, intact l → l.1.1 = i := by
      by_cases h : ∃ l, intact l
      · obtain ⟨t,ht⟩ := h
        exact ⟨t.1.1,fun l hl => address_unique S small l t (ok l hl) (ok t ht)⟩
      · exact ⟨i₀,fun l hl => (h ⟨l,hl⟩).elim⟩
    refine ⟨i,?_⟩
    apply le_trans _ ((endpoint_bound hf c).trans (hc.trans (by omega)))
    refine sum_le_sum fun l _ => ?_
    by_cases h : f (.inr l) = 0
    · simp [h]
    apply Nat.mul_le_mul_right
    by_cases he : c (low a l) + c (high a l) = 0
    · simp [hi l ⟨h,he⟩]
    · exact (mark_le _).trans (by omega)
  · push Not at small
    obtain ⟨j,hj⟩ := small
    have hsize := hs j hj
    let good := fun W : Words d m => mark (output (S j) (W j) = true)
    let price := fun x : End d m => good x.1 + c x
    have hgood : 4 * (∑ W, good W) = count d m := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < (4 : ℕ) ^ m by positivity)
      rw [mul_left_comm]
      unfold good
      rw [marginal_word j (fun w => mark (output (S j) w = true)),mul_left_comm,
        balanced (S j) hj,mul_comm]
    have hprice : (∑ x, price x) = 10 * (∑ W, good W) + ∑ x, c x := by
      unfold price
      rw [sum_add_distrib,Fintype.sum_prod_type (fun x : End d m => good x.1)]
      simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← mul_sum]
    have hcost (l : Lamp a) (hl : f (.inr l) ≠ 0) (x : End d m) (hx : hits a x l) :
        1 ≤ price x := by
      by_cases he : c x = 0
      · unfold price good
        rw [mark_of (ha _ hl _ hx he j)]
        omega
      · exact le_trans (by omega : 1 ≤ c x) (Nat.le_add_left _ _)
    have hh : 2 * (∑ l, mark (l.1.1 ≠ i₀) * f (.inr l)) ≤ ∑ x, price x := by
      apply le_trans _ (endpoint_bound hf price)
      rw [mul_sum]
      refine sum_le_sum fun l _ => ?_
      by_cases hl : f (.inr l) = 0
      · simp [hl]
      rw [← mul_assoc]
      apply Nat.mul_le_mul_right
      have h₁ := hcost l hl _ (Or.inl rfl)
      have h₂ := hcost l hl _ (Or.inr rfl)
      have := mark_le (l.1.1 ≠ i₀)
      omega
    exact ⟨i₀,by omega⟩

end KahnDisproof.Digit
