module

public import KahnDisproof.DigitMode

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Digit
open Tests Petersen

variable {q d m D p b k : ℕ} {a : Addr q d m} [NeZero d]
  {h : Fin q → Bool} {R : Fin k → Atom a → ℕ}

theorem hole_count (hu : (∑ i, units (h i)) = D)
    (hr : ∀ t, feasible a (R t)) (he : ∀ e, (∑ t, R t e) = b * weight a h e) :
    (∑ t, holes a (R t)) + Fintype.card (Site d m) * (b * D) =
      Fintype.card (Site d m) * k := by
  have one (s : Site d m) : (∑ t, hole a (R t) s) + b * D = k := by
    have ht := sum_congr (rfl : (univ : Finset (Fin k)) = univ) fun t _ =>
      Nat.sub_add_cancel (hr t (.inl s))
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_one] at ht
    have hh : (∑ t, load a (R t) (.inl s)) = b * D := by
      unfold load
      rw [sum_comm]
      simp only [← mul_sum,he]
      rw [← site_degree a h hu s,load,mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [hh] at ht
    exact ht
  have ht := sum_congr (rfl : (univ : Finset (Site d m)) = univ) fun s _ => one s
  rw [sum_add_distrib,sum_comm,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul] at ht
  exact ht

theorem local_bound {f : Atom a → ℕ} (hf : feasible a f) (c : Patch a) (r : Role) :
    degree (fun e => f (.inr (c,e))) r ≤ 1 := by
  have ht := hf (ep a (tip a c r))
  rw [ep_load] at ht
  have h : (∑ l : Lamp a, mark (hits a (tip a c r) l) * f (.inr l)) ≤ 1 := by omega
  rw [Fintype.sum_prod_type] at h
  apply le_trans _ ((one_term _ c).trans h)
  rw [degree,incident,sum_filter]
  refine sum_le_sum fun e _ => ?_
  split
  next he =>
    have hh : hits a (tip a c r) (c,e) := (pins _ _ _).mpr ⟨rfl,he⟩
    rw [mark_of hh,one_mul]
  next => exact Nat.zero_le _

omit [NeZero d] in
theorem collect (hu : (∑ i, units (h i)) = D) (hp : (∑ i, (h i).toNat) = p)
    (μ : Fin k → Fin q)
    (hall : ∀ c : Patch a, 2 * (b * units (h c.1) + (h c.1).toNat) ≤
      2 * (univ.filter (fun t => μ t = c.1)).card +
      ∑ t, mark (c.1 ≠ μ t) * (∑ e, R t (.inr (c,e)))) :
    2 * (b * D + p) * count d m ≤ 2 * k * count d m +
      4 ^ d * ∑ t, ∑ l : Lamp a, mark (l.1.1 ≠ μ t) * R t (.inr l) := by
  let F := fun l : Lamp a => ∑ t, mark (l.1.1 ≠ μ t) * R t (.inr l)
  let size := fun i => (univ.filter (fun t => μ t = i)).card
  have hsize : ∑ i, size i = k := by
    unfold size
    simp_rw [← mark_sum]
    rw [sum_comm]
    simp only [sum_mark_eq,sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin]
  have one (i : Fin q) : 2 * (b * units (h i) + (h i).toNat) * count d m ≤
      2 * size i * count d m + 4 ^ d * ∑ z : Shifts a i, ∑ e, F (⟨i,z⟩,e) := by
    have fixed (z : Shifts a i) :
        2 * (b * units (h i) + (h i).toNat) ≤ 2 * size i + ∑ e, F (⟨i,z⟩,e) := by
      unfold F
      rw [sum_comm]
      simp_rw [← mul_sum]
      exact hall ⟨i,z⟩
    have ht := sum_le_sum (s := univ) fun z _ => fixed z
    rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_univ] at ht
    rw [← copy_size a i]
    have hh := Nat.mul_le_mul_left (4 ^ d) ht
    linarith only [hh]
  have ht := sum_le_sum (s := univ) fun i _ => one i
  rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,← mul_sum,← mul_sum,
    sum_add_distrib,← mul_sum,hu,hp,hsize] at ht
  rw [sum_comm (s := (univ : Finset (Fin k))) (t := (univ : Finset (Lamp a))),
    Fintype.sum_prod_type,Fintype.sum_sigma]
  exact ht

set_option maxHeartbeats 800000 in
theorem count_bound (hu : (∑ i, units (h i)) = D) (hp : (∑ i, (h i).toNat) = p)
    (hq : 1 ≤ q) (ho : Odd b) (hc : HasProperEdgeColoring (replicateEdges (system a h) b) k) :
    p ≤ 1656401 * d * 4 ^ (d - 1) * (k - b * D) := by
  have hmin := rep_min (maximum a h hu) hc
  obtain ⟨C,hC,hp'⟩ := (block_colors (support_card a) (weight a h) b k).mp hc
  let F := fun t e => mark (t ∈ C e)
  have hr (t) : feasible a (F t) := by
    intro v
    unfold load F
    simp_rw [← mark_and]
    apply (sum_at_most_one _).mpr
    rintro e f ⟨he,ht⟩ ⟨hf,hs⟩
    by_contra hn
    exact disjoint_left.mp (hp' e f hn v he hf) ht hs
  have he (e) : ∑ t, F t e = b * weight a h e := (mark_mem_sum _).trans (hC e)
  choose μ hm using fun t => mode_bound hq (hr t)
  have hall (c : Patch a) : 2 * (b * units (h c.1) + (h c.1).toNat) ≤
      2 * (univ.filter (fun t => μ t = c.1)).card +
      ∑ t, mark (c.1 ≠ μ t) * (∑ e, F t (.inr (c,e))) := by
    have ht := local_defect ho (h c.1) (univ.filter (fun t => μ t = c.1))
      (fun t e => F t (.inr (c,e))) (fun t => local_bound (hr t) c)
      (fun e => he (.inr (c,e)))
    simpa only [mem_filter,mem_univ,true_and,ne_eq,eq_comm] using ht
  have total := collect (R := F) hu hp μ hall
  have h₁ := sum_le_sum (s := univ) fun t _ => hm t
  rw [← mul_sum] at h₁
  have h₂ := hole_count hu hr he
  rw [site_card] at h₂
  let t := k - b * D
  have heq : k = b * D + t := by unfold t; omega
  have hh : (∑ i, holes a (F i)) = (1510 * d + 510) * count d m * t := by
    have h := congrArg (fun z => (1510 * d + 510) * count d m * z) heq
    linarith only [h,h₂]
  rw [hh] at h₁
  have hc' : 2 * p * count d m ≤ 2 * t * count d m +
      4 ^ d * (410 * ((1510 * d + 510) * count d m * t)) := by
    have hl := Nat.mul_le_mul_left (4 ^ d) h₁
    have h := congrArg (fun z => 2 * z * count d m) heq
    linarith only [hl,h,total]
  have hd := NeZero.pos d
  have hs : 1510 * d + 510 ≤ 2020 * d := by omega
  have hfour : (4 : ℕ) ^ d = 4 * 4 ^ (d-1) := by rw [← pow_succ',Nat.sub_add_cancel hd]
  rw [hfour] at hc'
  have hside := Nat.mul_le_mul_right (4 ^ (d-1) * count d m * t) hs
  have hsmall : 1 ≤ d * 4 ^ (d-1) := Nat.mul_pos hd (by positivity)
  have hterm := Nat.mul_le_mul_right (count d m * t) hsmall
  apply Nat.le_of_mul_le_mul_right _ (show 0 < count d m by unfold count; positivity)
  change _ ≤ 1656401 * d * 4 ^ (d - 1) * t * count d m
  linarith only [hc',hside,hterm]

end KahnDisproof.Digit
