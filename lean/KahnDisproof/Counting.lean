module

public import KahnDisproof.Mode

@[expose] public section

/-!
Count holes first by color, then by designated point. Each copy
either receives four colors assigned to its mode or contains a job
colored from another mode. Multiplying by four keeps both counts
integral. The loss term permits one proof for both lower bounds.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Gadget

open Ports Tests Petersen

variable {q a : ℕ}

def loss (k : Keep q) (n : N q) := Fintype.card (Labels (full q) n) - Fintype.card (Labels k n)

theorem degree_formula (k : Keep q) (v : KahnVert q) :
    vertexDeg (graph k) v =
    (∑ n ∈ nStar v, Fintype.card (Labels k n)) + ∑ l, mark (v ∈ lightSupp l) := by
  have ht := load_eq k (fun _ => True) v
  simpa only [and_true, load, bits, lamps, mark_true, sum_const, card_univ, smul_eq_mul,
    mul_one, ← vertex_sum] using ht

theorem deficit_site (k : Keep q) (s : Site q) :
    vertexDeg (graph k) (.inl s) + (∑ n ∈ nStar (.inl s), loss k n) = 3 * q := by
  rw [← designated_degree s, degree_formula, degree_formula, add_right_comm, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  unfold loss
  apply Nat.add_sub_of_le
  rw [group_size, group_size, ite_eq_left (show full q n = true from rfl)]
  split <;> omega

theorem deficit (k : Keep q) :
    Fintype.card (Site q) * (3 * q) ≤
    (∑ s : Site q, vertexDeg (graph k) (.inl s)) + 3 * ∑ n, loss k n := by
  have ht := sum_congr (rfl : (univ : Finset (Site q)) = univ) fun s _ => deficit_site k s
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ] at ht
  rw [← ht]
  apply Nat.add_le_add_left
  have heach (s : Site q) := sum_on (nStar (.inl s)) (loss k)
  simp_rw [← heach]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [← sum_mul]
  apply Nat.mul_le_mul_right
  simp_rw [← node_mem]
  have he := mark_mem_sum (nodeSupp n)
  rw [Fintype.sum_sum_type, node_size] at he
  omega

def classes (k : Keep q) (c : Job k → Fin a) (t : Fin a) (e : Job k) := c e = t

def hcount (k : Keep q) (c : Job k → Fin a) (t : Fin a) :=
  holes (bits k (classes k c t)) (lamps k (classes k c t))

def proper (k : Keep q) (c : Job k → Fin a) :=
  ∀ e f, e ≠ f → c e = c f → Disjoint ((graph k).support e) ((graph k).support f)

theorem class_ok {k : Keep q} {c : Job k → Fin a} (hc : proper k c) (t : Fin a) :
    feasible (bits k (classes k c t)) (lamps k (classes k c t)) := by
  intro s
  rw [← load_eq]
  exact (assignment_bound (graph k) (classes k c t)).mpr
    (fun e f hn he hf => hc e f hn (Eq.trans he (Eq.symm hf))) (.inl s)

theorem sum_holes {k : Keep q} {c : Job k → Fin a} (hc : proper k c) :
    (∑ t, hcount k c t) + Fintype.card (Site q) * (3 * q) ≤
      Fintype.card (Site q) * a + 3 * ∑ n, loss k n := by
  let m := fun t s => miss (bits k (classes k c t)) (lamps k (classes k c t)) s
  have one (s : Site q) : (∑ t, m t s) + vertexDeg (graph k) (.inl s) = a := by
    have he (t : Fin a) : m t s +
        (∑ e, mark (Sum.inl s ∈ (graph k).support e ∧ classes k c t e)) = 1 := by
      rw [load_eq]
      exact Nat.sub_add_cancel (class_ok hc t s)
    have ht := sum_congr (rfl : (univ : Finset (Fin a)) = univ) fun t _ => he t
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin] at ht
    have sumc (e : Job k) : ∑ t, mark (classes k c t e) = 1 :=
      sum_mark_eq (c e)
    rw [sum_comm] at ht
    simp only [mark_and, ← mul_sum, sumc, mul_one, ← vertex_sum] at ht
    exact ht
  have tall := sum_congr (rfl : (univ : Finset (Site q)) = univ) fun s _ => one s
  rw [sum_add_distrib, sum_comm, sum_const, smul_eq_mul, card_univ] at tall
  change (∑ t, hcount k c t) + _ = _ at tall
  have := deficit k
  omega

def foreign (μ : Fin a → Fin q) (f : Light q → Fin a) (l : Light q) :=
  mark (mode l ≠ μ (f l))

theorem one_copy (μ : Fin a → Fin q) (f : Light q → Fin a)
    (hf : ∀ c e t, e ≠ t → adjacent e t → f (c,e) ≠ f (c,t))
    (c : Copy q) :
    4 ≤ (∑ t, mark (μ t = c.1)) + 4 * (∑ e, foreign μ f (c,e)) := by
  by_cases hn : (∑ e, foreign μ f (c,e)) = 0
  · have ht (e : Fin 15) : μ (f (c,e)) = c.1 := by
      have he := sum_zero_at hn e
      by_contra h
      exact Nat.zero_ne_one (he.symm.trans (mark_of (Ne.symm h)))
    by_contra hh
    have hl : Fintype.card {t // μ t = c.1} ≤ Fintype.card (Fin 3) := by
      rw [Fintype.card_subtype, Fintype.card_fin, ← mark_sum]
      omega
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hl
    exact no_three (fun e => g ⟨f (c,e),ht e⟩)
      (fun e t he ha h => hf c e t he ha (congrArg Subtype.val (g.injective h)))
  · omega

theorem all_copies (μ : Fin a → Fin q) (f : Light q → Fin a)
    (hf : ∀ c e t, e ≠ t → adjacent e t → f (c,e) ≠ f (c,t)) :
    4 * q * 4 ^ q ≤ a * 4 ^ q + 16 * ∑ l, foreign μ f l := by
  have each (i : Fin q) :
      4 * 4 ^ q ≤ (∑ t, mark (μ t = i)) * 4 ^ q +
        16 * ∑ z : Shift i, ∑ e, foreign μ f (⟨i,z⟩,e) := by
    have h : (∑ _z : Shift i, (4 : ℕ)) ≤
        ∑ z : Shift i, ((∑ t, mark (μ t = i)) + 4 * ∑ e, foreign μ f (⟨i,z⟩,e)) :=
      sum_le_sum fun z _ => one_copy μ f hf ⟨i,z⟩
    rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
      card_univ, ← mul_sum] at h
    rw [← shift_card i]
    nlinarith only [h]
  have h := sum_le_sum (s := univ) fun i _ => each i
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, sum_add_distrib, ← sum_mul,
    ← mul_sum, sum_comm] at h
  simp only [sum_mark_eq, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  convert h using 1; ring

theorem edges_differ {k : Keep q} {c : Job k → Fin a} (hc : proper k c)
    (p : Copy q) (e t : Fin 15) (he : e ≠ t) (ha : adjacent e t) :
    c (.inr (p,e)) ≠ c (.inr (p,t)) := by
  intro h
  have hd : Disjoint (lightSupp (p,e)) (lightSupp (p,t)) :=
    hc (.inr (p,e)) (.inr (p,t)) (by simp [he]) h
  apply ha
  refine disjoint_left.mpr fun {r} hr hs => ?_
  exact disjoint_left.mp hd
    ((ep_mem (point p r) (p,e)).mpr ((touch_iff _ _).mpr ⟨rfl,hr⟩))
    ((ep_mem (point p r) (p,t)).mpr ((touch_iff _ _).mpr ⟨rfl,hs⟩))

theorem mode_count (hq : 2 ≤ q) {k : Keep q} {c : Job k → Fin a} (hc : proper k c) :
    4 * q * 4 ^ q ≤ a * 4 ^ q + 16 * (4080 * ∑ t, hcount k c t) := by
  choose μ hμ using fun t => mode_lemma hq (class_ok hc t)
  let f : Light q → Fin a := fun l => c (.inr l)
  apply (all_copies μ f (edges_differ hc)).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have ht := sum_le_sum (s := univ) fun t _ => hμ t
  rw [sum_comm, ← mul_sum] at ht
  apply le_trans _ ht
  refine sum_le_sum fun l _ => ?_
  have hm : lamps k (classes k c (f l)) l = 1 := mark_of (show c (.inr l) = f l from rfl)
  apply le_trans _ (one_term (fun t => mark (mode l ≠ μ t) * lamps k (classes k c t) l) (f l))
  rw [hm, mul_one]
  exact le_rfl

theorem gap_bound (hq : 2 ≤ q) (k : Keep q) (penalty : ℕ)
    (hl : 3 * (∑ n, loss k n) ≤ 1265 * 4 ^ q * penalty)
    (hc : HasProperEdgeColoring (graph k) a) :
    247737604 * (3 * q) ≤ 247737603 * (a + penalty) := by
  obtain ⟨c,hc⟩ := hc
  have h₁ := sum_holes (k := k) (c := c) hc
  have h₂ := mode_count hq (k := k) (c := c) hc
  rw [site_card] at h₁
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (4 : ℕ) ^ q by positivity)
  linarith only [h₁, h₂, hl, Nat.zero_le (penalty * 4 ^ q)]

theorem full_bound (hq : 2 ≤ q) (hc : HasProperEdgeColoring (graph (full q)) a) :
    247737604 * (3 * q) ≤ 247737603 * a :=
  gap_bound hq (full q) 0 (by simp [loss]) hc

end KahnDisproof.Gadget
