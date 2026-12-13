module

public import KahnDisproof.Cover

@[expose] public section

/-!
Lemma 4.1. Failed words are charged to row holes or port errors.
In the stable case every light job of a different mode has a marked
endpoint. Otherwise the total number of endpoints suffices. The load
inequalities remain valid when any set of variable nodes is deleted.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Gadget

open Ports Tests Petersen
variable {q : ℕ}

def miss (b : N q → ℕ) (d : Light q → ℕ) (s : Site q) := 1 - load b d (.inl s)
def holes (b : N q → ℕ) (d : Light q → ℕ) := ∑ s, miss b d s
def feasible (b : N q → ℕ) (d : Light q → ℕ) := ∀ s : Site q, load b d (.inl s) ≤ 1

variable {b : N q → ℕ} {d : Light q → ℕ}

theorem hole_parts (b : N q → ℕ) (d : Light q → ℕ) :
    (∑ l, gap name b l) + (∑ w, ∑ r, (1 - ∑ n ∈ row w r, b n)) ≤ holes b d := by
  unfold holes
  rw [Fintype.sum_sum_type (miss b d),
    Fintype.sum_sum_type (fun t : Eqn q ⊕ Endpoint q => miss b d (.inr t)),
    Fintype.sum_prod_type (fun e : Eqn q => miss b d (.inr (.inl e)))]
  have hl (l : L q) : miss b d (.inl l) = gap name b l := by
    rw [miss, link_load, gap]
  have hr (w : Word q) (r : Fin 5) : miss b d (.inr (.inl (w,r))) =
      1 - ∑ n ∈ row w r, b n := by
    change 1 - load b d (eqPt (w,r)) = _
    rw [eq_load]
  simp only [hl, hr]
  rw [← add_assoc]
  exact Nat.le_add_right _ _

theorem decode_all (h : feasible b d) :
    ∃ val : Var q → Bool, (∑ p, mismatch b val p) ≤ 33 * holes b d ∧
      (∑ w, bad (readX val) w) ≤ 34 * holes b d := by
  have hl (l : L q) : b (left l) + b (right (wire name) l) ≤ 1 := by
    rw [← link_load b d]; exact h _
  obtain ⟨val,hv⟩ := decode name b hl polarity
  change (∑ p, mismatch b val p) ≤ _ at hv
  have hh := hole_parts b d
  refine ⟨val, by omega, ?_⟩
  have hw (w : Word q) : bad (readX val) w ≤
      (∑ r, (1 - ∑ n ∈ row w r, b n)) + ∑ s, mismatch b val (w,s) := by
    by_cases he : (∑ r, (1 - ∑ n ∈ row w r, b n)) + (∑ s, mismatch b val (w,s)) = 0
    · have ht (r : Fin 5) : ∑ n ∈ row w r, b n = 1 := by
        have hs : load b d (eqPt (w,r)) ≤ 1 := h (.inr (.inl (w,r)))
        rw [eq_load] at hs
        have hr := sum_zero_at ((zeros he).1) r
        omega
      rw [pass w b val ht (sum_zero_at ((zeros he).2))]
      exact Nat.zero_le _
    · exact (mark_le _).trans (by omega)
  apply (sum_le_sum (s := univ) fun w _ => hw w).trans
  rw [sum_add_distrib]
  rw [Fintype.sum_prod_type (mismatch b val)] at hv
  omega

theorem end_cap (h : feasible b d) (x : Endpoint q) :
    b (readNode (endPort x)) + ∑ l, mark (touch x l) * d l ≤ 1 := by
  rw [← ep_load]
  exact h (.inr (.inr x))

theorem touch_charge (l : Light q) (cost : Endpoint q → ℕ) :
    ∑ x, mark (touch x l) * cost x = cost (lo l) + cost (hi l) := by
  have he (x : Endpoint q) : mark (touch x l) = mark (x ∈ ({lo l,hi l} : Finset _)) :=
    mark_congr (by simp [touch])
  simp_rw [he]
  have hn : lo l ∉ ({hi l} : Finset (Endpoint q)) := by
    rw [mem_singleton]
    exact lo_ne_hi l
  rw [sum_on, sum_insert hn, sum_singleton]

theorem endpoint_bound (h : feasible b d) (cost : Endpoint q → ℕ) :
    ∑ l, (cost (lo l) + cost (hi l)) * d l ≤ ∑ x, cost x := by
  simp_rw [← touch_charge, sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have hs := end_cap h x
  have he (l : Light q) : mark (touch x l) * cost x * d l = cost x * (mark (touch x l) * d l) :=
    by ring
  simp_rw [he, ← mul_sum]
  exact (Nat.mul_le_mul_left (cost x) (show (∑ l, mark (touch x l) * d l) ≤ 1 by omega)).trans
    (le_of_eq (mul_one _))

theorem light_total (h : feasible b d) : ∑ l, d l ≤ 5 * 4 ^ q := by
  have ht := endpoint_bound h (fun _ => 1)
  simp only [← mul_sum, sum_const, smul_eq_mul, mul_one, card_univ, Endpoint,
    Fintype.card_prod, word_card, Fintype.card_fin] at ht
  omega

def charge (b : N q → ℕ) (val : Var q → Bool) (g : Mask q → Bool) (x : Endpoint q) :=
  mark (readX val (C x.1) ≠ g (C x.1)) + mismatch b val (endPort x)

theorem marked_bound (val : Var q → Bool) (g : Mask q → Bool) (b : N q → ℕ) :
    ∑ x, charge b val g x ≤
      10 * (∑ w, mark (readX val (C w) ≠ g (C w))) + ∑ p, mismatch b val p := by
  unfold charge
  rw [sum_add_distrib]
  apply Nat.add_le_add
  · rw [Fintype.sum_prod_type]
    rw [mul_sum]
    refine sum_le_sum fun _ _ => le_of_eq ?_
    dsimp only
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type (mismatch b val)]
    refine sum_le_sum fun w _ => ?_
    rw [Fintype.sum_sum_type]
    exact Nat.le_add_left _ _

theorem unmarked (h : feasible b d) (val : Var q → Bool) (g : Mask q → Bool)
    (x : Endpoint q) (l : Light q) (ht : touch x l) (hl : d l ≠ 0)
    (hc : charge b val g x = 0) : g (C x.1) = true := by
  have he := one_term (fun j => mark (touch x j) * d j) l
  rw [mark_of ht, one_mul] at he
  have hx := end_cap h x
  have hb : b (readNode (endPort x)) = 0 := by omega
  have hv : readX val (C x.1) = g (C x.1) := by
    by_contra hn
    rw [charge, mark_of hn] at hc
    omega
  have hn : mismatch b val (endPort x) = 0 := by unfold charge at hc; omega
  change mark (b (readNode (endPort x)) ≠ mark ((!readX val (C x.1)) = true)) = 0 at hn
  rw [hb, hv] at hn
  cases heq : g (C x.1) <;> simp [heq] at hn ⊢

theorem mode_lemma (hq : 2 ≤ q) (h : feasible b d) :
    ∃ i : Fin q, (∑ l, mark (mode l ≠ i) * d l) ≤ 4080 * holes b d := by
  obtain ⟨val,hv,hf⟩ := decode_all h
  let i₀ : Fin q := ⟨0, by omega⟩
  by_cases hs : 24 * (∑ w, bad (readX val) w) < 4 ^ q
  · obtain ⟨g,hg,_,hc⟩ := stability (readX val) hs
    obtain ⟨i,hiCoord⟩ : ∃ i : Fin q, ∀ a, g a = true → i ∈ a := by
      rcases hg with hz | ⟨i,hi⟩
      · exact ⟨i₀, fun a ha => by simp [hz] at ha⟩
      · exact ⟨i, fun a ha => of_decide_eq_true ((hi a).symm.trans ha)⟩
    let c := charge b val g
    refine ⟨i, ?_⟩
    calc
      _ ≤ ∑ l, (c (lo l) + c (hi l)) * d l := by
        refine sum_le_sum fun l _ => ?_
        by_cases hl : d l = 0
        · simp [hl]
        apply Nat.mul_le_mul_right
        by_cases ha : c (lo l) + c (hi l) = 0
        · have h₁ := hiCoord _ (unmarked h val g (lo l) l (Or.inl rfl) hl (by unfold c at ha; omega))
          have h₂ := hiCoord _ (unmarked h val g (hi l) l (Or.inr rfl) hl (by unfold c at ha; omega))
          have he := mem_inter.mpr ⟨h₁,h₂⟩
          rw [unique_mode, mem_singleton] at he
          simp [he]
        · exact (mark_le _).trans (by omega)
      _ ≤ ∑ x, c x := endpoint_bound h c
      _ ≤ _ := (marked_bound val g b).trans (by omega)
  · refine ⟨i₀, ?_⟩
    apply le_trans _ ((light_total h).trans (by omega : 5 * 4 ^ q ≤ 4080 * holes b d))
    exact sum_le_sum fun l _ => (Nat.mul_le_mul_right (d l) (mark_le _)).trans
      (le_of_eq (one_mul _))

/-- A hole is a designated point covered by no member of the matching. -/
def missed (k : Keep q) (M : Finset (Job k)) : Finset (Site q) :=
  univ.filter fun s => ∀ e ∈ M, Sum.inl s ∉ (graph k).support e

theorem holes_card (k : Keep q) (M : Finset (Job k)) :
    holes (bits k (· ∈ M)) (lamps k (· ∈ M)) = (missed k M).card := by
  unfold holes missed
  rw [← mark_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [miss, ← load_eq]
  by_cases h : ∀ e ∈ M, Sum.inl s ∉ (graph k).support e
  · rw [mark_of h]
    have he (e : Job k) : mark (Sum.inl s ∈ (graph k).support e ∧ e ∈ M) = 0 :=
      mark_not fun hh => h e hh.2 hh.1
    simp only [he, sum_const_zero, Nat.sub_zero]
  · rw [mark_not h]
    push Not at h
    obtain ⟨e,he,hv⟩ := h
    apply Nat.sub_eq_zero_of_le
    have ht := one_term (fun f => mark (Sum.inl s ∈ (graph k).support f ∧ f ∈ M)) e
    rw [mark_of (And.intro hv he)] at ht
    exact ht

/-- The mode bound on labeled matchings for an arbitrary choice of retained nodes. -/
theorem matching_mode (hq : 2 ≤ q) (k : Keep q) (M : Finset (Job k))
    (hm : IsMatching (graph k) M) :
    ∃ i : Fin q, (univ.filter (fun l : Light q => mode l ≠ i ∧ Sum.inr l ∈ M)).card ≤
      4080 * (missed k M).card := by
  have hf : feasible (bits k (· ∈ M)) (lamps k (· ∈ M)) := by
    intro s
    rw [← load_eq]
    exact (assignment_bound (graph k) (· ∈ M)).mpr
      (fun e f hn he ht => hm e he f ht hn) (.inl s)
  obtain ⟨i,hi⟩ := mode_lemma hq hf
  refine ⟨i, ?_⟩
  rw [← holes_card, ← mark_sum]
  simp only [mark_and]
  exact hi

end KahnDisproof.Gadget
