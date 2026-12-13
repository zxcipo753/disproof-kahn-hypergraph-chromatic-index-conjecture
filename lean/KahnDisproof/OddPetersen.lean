module

public import KahnDisproof.Petersen

@[expose] public section

/-!
The three edges 7, 10 and 11 have even intersection with every
perfect matching. With just one foreign edge the deficient row can
be repaired, since all other rows are perfect.
-/

noncomputable section
open Finset

namespace KahnDisproof.Petersen

abbrev Ed := Fin 15
abbrev Role := Fin 10

def incident (v : Role) := univ.filter (fun e => v ∈ ends e)
def degree (x : Ed → ℕ) (v : Role) := ∑ e ∈ incident v, x e

theorem handshake (x : Ed → ℕ) : ∑ v, degree x v = 2 * ∑ e, x e := by
  have h (v : Role) : degree x v = ∑ e, mark (v ∈ ends e) * x e := by
    unfold degree incident
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : v ∈ ends e <;> simp [he]
  simp_rw [h]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun e _ => by rw [← sum_mul,mark_mem_sum]; simp [ends,different]

private theorem parity_equations (x : Ed → ℕ)
    (h0 : x 0 + x 4 + x 10 = 1)
    (h1 : x 0 + x 1 + x 11 = 1)
    (h2 : x 1 + x 2 + x 12 = 1)
    (h3 : x 2 + x 3 + x 13 = 1)
    (h4 : x 3 + x 4 + x 14 = 1)
    (h5 : x 5 + x 8 + x 10 = 1)
    (h6 : x 6 + x 9 + x 11 = 1)
    (h7 : x 5 + x 7 + x 12 = 1)
    (h8 : x 6 + x 8 + x 13 = 1)
    (h9 : x 7 + x 9 + x 14 = 1) :
    x 7 + x 10 + x 11 = 0 ∨ x 7 + x 10 + x 11 = 2 := by
  by_cases e10 : x 10 = 0
  · by_cases e11 : x 11 = 0
    · by_cases e7 : x 7 = 0
      · omega
      · omega
    · omega
  · by_cases e11 : x 11 = 0
    · omega
    · omega

set_option maxHeartbeats 800000 in
theorem parity_perfect (x : Ed → ℕ) (h : ∀ v, degree x v = 1) :
    ∃ z : ℕ, x 7 + x 10 + x 11 = 2 * z := by
  have h0 := h 0
  rw [degree,show incident 0 = {0,4,10} by decide] at h0
  have h1 := h 1
  rw [degree,show incident 1 = {0,1,11} by decide] at h1
  have h2 := h 2
  rw [degree,show incident 2 = {1,2,12} by decide] at h2
  have h3 := h 3
  rw [degree,show incident 3 = {2,3,13} by decide] at h3
  have h4 := h 4
  rw [degree,show incident 4 = {3,4,14} by decide] at h4
  have h5 := h 5
  rw [degree,show incident 5 = {5,8,10} by decide] at h5
  have h6 := h 6
  rw [degree,show incident 6 = {6,9,11} by decide] at h6
  have h7 := h 7
  rw [degree,show incident 7 = {5,7,12} by decide] at h7
  have h8 := h 8
  rw [degree,show incident 8 = {6,8,13} by decide] at h8
  have h9 := h 9
  rw [degree,show incident 9 = {7,9,14} by decide] at h9
  norm_num [← add_assoc] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  rcases parity_equations x h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 with he | he
  · exact ⟨0,he⟩
  · exact ⟨1,he⟩

theorem cap_five (x : Ed → ℕ) (h : ∀ v, degree x v ≤ 1) :
    ∑ e, x e ≤ 5 := by
  have ht := sum_le_sum (s := univ) fun v _ => h v
  rw [handshake,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_one] at ht
  omega

theorem saturated (x : Ed → ℕ) (h : ∀ v, degree x v ≤ 1)
    (ht : ∑ e, x e = 5) (v : Role) : degree x v = 1 := by
  by_contra hn
  have he := sum_lt_sum (s := univ) (fun u _ => h u) ⟨v,mem_univ _,lt_of_le_of_ne (h v) hn⟩
  rw [handshake,ht,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at he
  omega

variable {I : Type} [Fintype I] {b : ℕ}

theorem odd_impossible (ho : Odd b) (x : I → Ed → ℕ)
    (hp : ∀ i v, degree (x i) v = 1) (he : ∀ e, ∑ i, x i e = b) : False := by
  choose z hz using fun i => parity_perfect (x i) (hp i)
  have ht := sum_congr (rfl : (univ : Finset I) = univ) fun i _ => hz i
  rw [sum_add_distrib,sum_add_distrib,he,he,he,← mul_sum] at ht
  obtain ⟨k,hk⟩ := ho
  omega

/-- The nonnegative vector y counts the foreign copies of each edge. -/
theorem defect (ho : Odd b) (x : I → Ed → ℕ) (y : Ed → ℕ)
    (hp : ∀ i v, degree (x i) v ≤ 1) (he : ∀ e, (∑ i, x i e) + y e = b) :
    2 * (3 * b + 1) ≤ 2 * Fintype.card I + ∑ e, y e := by
  classical
  let d := fun i => 5 - ∑ e, x i e
  have hsum : (∑ i, d i) + 15 * b = 5 * Fintype.card I + ∑ e, y e := by
    have hh := sum_congr (rfl : (univ : Finset Ed) = univ) fun e _ => he e
    rw [sum_add_distrib,sum_comm,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
    have hx := sum_congr (rfl : (univ : Finset I) = univ) fun i _ =>
      Nat.sub_add_cancel (cap_five (x i) (hp i))
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at hx
    unfold d
    omega
  by_contra hn
  have hcard : Fintype.card I = 3 * b := by omega
  have hd : (∑ i, d i) = ∑ e, y e := by omega
  have h₁ : (∑ e, y e) ≤ 1 := by omega
  have repair (i : I) (v : Role) :
      degree (x i) v + d i * degree y v = 1 := by
    have tight (j : I) (hj : d j = 0) : degree (x j) v = 1 :=
      saturated _ (hp j) (by have := cap_five _ (hp j); unfold d at hj; omega) v
    by_cases hi : d i = 0
    · rw [hi,zero_mul,add_zero]; exact tight i hi
    have hdi := one_term d i
    have hi1 : d i = 1 := by omega
    have hrest : (∑ j ∈ univ.erase i, d j) = 0 := by
      have := add_sum_erase univ d (mem_univ i)
      omega
    have rest (j) (hj : j ∈ univ.erase i) : degree (x j) v = 1 := by
      apply tight
      exact Nat.eq_zero_of_le_zero ((single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hj).trans_eq
        hrest)
    have ht := sum_congr (rfl : incident v = incident v) fun e _ => he e
    rw [sum_add_distrib,sum_comm,sum_const,smul_eq_mul] at ht
    change (∑ j, degree (x j) v) + degree y v = (incident v).card * b at ht
    rw [← add_sum_erase _ _ (mem_univ i),sum_congr rfl rest,sum_const,smul_eq_mul,
      card_erase_of_mem (mem_univ i),card_univ,hcard,mul_one,show (incident v).card = 3 from cubic v] at ht
    have hb1 : 1 ≤ b := by obtain ⟨k, rfl⟩ := ho; omega
    rw [hi1,one_mul]; omega
  apply odd_impossible ho (fun i e => x i e + d i * y e)
  · intro i v
    change (∑ e ∈ incident v, (x i e + d i * y e)) = 1
    rw [sum_add_distrib,← mul_sum]; exact repair i v
  · intro e
    rw [sum_add_distrib,← sum_mul,hd]
    have hy := one_term y e
    rcases Nat.eq_zero_or_pos (∑ e, y e) with h | h
    · rw [h,zero_mul]; have := he e; omega
    · rw [show (∑ e, y e) = 1 by omega,one_mul]; exact he e

def active (heavy : Bool) (e : Ed) : Prop := heavy = true ∨ e ∈ petersenMatching 0
instance (heavy : Bool) (e : Ed) : Decidable (active heavy e) := by
  unfold active; infer_instance

def units (heavy : Bool) : ℕ := if heavy then 3 else 1

theorem spoke_defect (x : I → Ed → ℕ) (y : Ed → ℕ)
    (hp : ∀ i v, degree (x i) v ≤ 1)
    (he : ∀ e, (∑ i, x i e) + y e = b * mark (active false e)) :
    2 * b ≤ 2 * Fintype.card I + ∑ e, y e := by
  have ht := sum_congr (rfl : (univ : Finset Ed) = univ) fun e _ => he e
  have hsize : ∑ e, mark (active false e) = 5 := by rw [mark_sum]; decide +kernel
  rw [sum_add_distrib,sum_comm,← mul_sum,hsize] at ht
  have h := sum_le_sum (s := univ) fun i _ => cap_five (x i) (hp i)
  rw [sum_const,smul_eq_mul,card_univ] at h
  omega

theorem local_defect {a : ℕ} (ho : Odd b) (h : Bool) (T : Finset (Fin a))
    (x : Fin a → Ed → ℕ) (hp : ∀ i v, degree (x i) v ≤ 1)
    (he : ∀ e, (∑ i, x i e) = b * mark (active h e)) :
    2 * (b * units h + h.toNat) ≤ 2 * T.card +
      ∑ i, mark (i ∉ T) * (∑ e, x i e) := by
  let y := fun e => ∑ i ∈ Tᶜ, x i e
  have ht (e : Ed) : (∑ i : T, x i.val e) + y e = b * mark (active h e) := by
    rw [sum_coe_sort T (fun i => x i e)]
    exact (sum_add_sum_compl T _).trans (he e)
  have hy : (∑ i, mark (i ∉ T) * (∑ e, x i e)) = ∑ e, y e := by
    unfold y
    rw [sum_comm (s := (univ : Finset Ed)) (t := Tᶜ),← sum_on Tᶜ (fun i => ∑ e, x i e)]
    simp only [mem_compl]
  rw [hy,← Fintype.card_coe T]
  cases h
  · simpa [units] using spoke_defect (fun i : T => x i.val) y (fun i => hp i.val) ht
  · have ht' (e : Ed) : (∑ i : T, x i.val e) + y e = b := by simpa [active] using ht e
    simpa only [units,ite_true,Bool.toNat_true,mul_comm b] using
      defect ho (fun i : T => x i.val) y (fun i => hp i.val) ht'

end KahnDisproof.Petersen
