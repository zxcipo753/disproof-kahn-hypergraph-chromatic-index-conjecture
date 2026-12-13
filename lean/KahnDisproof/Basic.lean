module

public import KahnDisproof.SpecGate

@[expose] public section

/-!
Finite counting and coloring tools. The same indicator sums describe
loads at vertices, the number of copies in a color class, and holes.
The fractional cover is indexed by distinct matching sets, so repeated
rows must be combined before applying the definition.
-/

noncomputable section
open Finset

namespace KahnDisproof

open scoped Classical in
def mark (p : Prop) : ℕ := if p then 1 else 0

theorem mark_of {p : Prop} (h : p) : mark p = 1 := by unfold mark; rw [ite_eq_left h]

theorem mark_not {p : Prop} (h : ¬ p) : mark p = 0 := by unfold mark; rw [ite_eq_right h]

@[simp] theorem mark_true : mark True = 1 := mark_of trivial
@[simp] theorem mark_false : mark False = 0 := mark_not id

theorem mark_le (p : Prop) : mark p ≤ 1 := by
  unfold mark
  split <;> omega

theorem mark_congr {p r : Prop} (h : p ↔ r) : mark p = mark r :=
  congrArg mark (propext h)

theorem mark_and (p r : Prop) : mark (p ∧ r) = mark p * mark r := by
  by_cases h : p <;> simp [h]

theorem mark_compl (p : Prop) : mark p + mark (¬p) = 1 := by
  by_cases h : p <;> simp [h]

theorem mark_sum {X : Type*} (s : Finset X) (p : X → Prop) [DecidablePred p] :
    ∑ x ∈ s, mark (p x) = (s.filter p).card := by
  calc
    _ = ∑ x ∈ s.filter p, (1 : ℕ) := by
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : p x <;> simp [h]
    _ = _ := by simp

theorem mark_eq_sum {X : Type*} [Fintype X] (y : X) : ∑ x : X, mark (x = y) = 1 := by
  classical
  rw [mark_sum, show univ.filter (fun x => x = y) = {y} by ext; simp]
  simp

theorem sum_mark_eq {X : Type*} [Fintype X] (y : X) : ∑ x : X, mark (y = x) = 1 := by
  classical
  rw [mark_sum, show univ.filter (fun x => y = x) = {y} by ext; simp [eq_comm]]
  simp

theorem mark_mem_sum {X : Type*} [Fintype X] (s : Finset X) :
    ∑ x : X, mark (x ∈ s) = s.card := by
  classical
  rw [mark_sum, show univ.filter (fun x => x ∈ s) = s by ext; simp]

theorem sum_on {X : Type*} [Fintype X] (s : Finset X) (f : X → ℕ) :
    ∑ x : X, mark (x ∈ s) * f x = ∑ x ∈ s, f x := by
  classical
  calc
    _ = ∑ x ∈ univ.filter (fun x => x ∈ s), f x := by
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : x ∈ s <;> simp [h]
    _ = _ := by rw [show univ.filter (fun x => x ∈ s) = s by ext; simp]

theorem one_term {X : Type*} [Fintype X] (f : X → ℕ) (x : X) : f x ≤ ∑ y, f y :=
  single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ x)

theorem sum_zero_at {X : Type*} [Fintype X] {f : X → ℕ} (h : ∑ x, f x = 0) (x : X) :
    f x = 0 := le_antisymm ((one_term f x).trans (le_of_eq h)) (Nat.zero_le _)

theorem zeros {a b : ℕ} (h : a + b = 0) : a = 0 ∧ b = 0 := by omega

theorem sum_at_most_one {X : Type*} [Fintype X] (p : X → Prop) :
    (∑ x, mark (p x)) ≤ 1 ↔ ∀ x y, p x → p y → x = y := by
  classical
  rw [mark_sum, card_le_one]
  constructor
  · intro h x y hx hy
    exact @h x (mem_filter.mpr ⟨mem_univ _,hx⟩) y (mem_filter.mpr ⟨mem_univ _,hy⟩)
  · intro h x hx y hy
    exact h x y (mem_filter.mp hx).2 (mem_filter.mp hy).2

theorem sum_partition {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (g : X → Y) (f : X → ℕ) :
    ∑ y : Y, ∑ x ∈ univ.filter (fun x => g x = y), f x = ∑ x, f x := by
  simp only [sum_filter]
  rw [sum_comm]
  simp

section Hypergraph
variable {V E : Type*} [DecidableEq V] {H : MultiHypergraph V E} {a D : ℕ}

theorem list_to_proper (h : HasListEdgeColoring H a) : HasProperEdgeColoring H a := by
  obtain ⟨c, hc, hp⟩ := h (fun _ => range a) (fun _ => card_range a)
  exact ⟨fun e => ⟨c e, mem_range.mp (hc e)⟩,
    fun e f hne heq => hp e f hne (congrArg Fin.val heq)⟩

variable [Fintype E]

theorem vertex_sum (H : MultiHypergraph V E) (v : V) :
    vertexDeg H v = ∑ e, mark (v ∈ H.support e) := by
  simp [vertexDeg, degOn, mark_sum]

theorem deg_mono {S T : Finset V} (h : S ⊆ T) : degOn H T ≤ degOn H S :=
  card_le_card fun _ he => mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp he).2⟩

theorem assignment_bound (H : MultiHypergraph V E) (p : E → Prop) :
    (∀ v, (∑ e, mark (v ∈ H.support e ∧ p e)) ≤ 1) ↔
      ∀ e f, e ≠ f → p e → p f → Disjoint (H.support e) (H.support f) := by
  constructor
  · intro h e f hn he hf
    exact disjoint_left.mpr fun {x} hx hy =>
      hn ((sum_at_most_one _).mp (h x) e f ⟨hx,he⟩ ⟨hy,hf⟩)
  · intro h v
    apply (sum_at_most_one _).mpr
    rintro e f ⟨hx,he⟩ ⟨hy,hf⟩
    by_contra hn
    exact disjoint_left.mp (h e f hn he hf) hx hy

variable [DecidableEq E]

theorem fractional_degree {F : ℝ} (h : HasFractionalEdgeColoring H F) (v : V) :
    (vertexDeg H v : ℝ) ≤ F := by
  obtain ⟨I, w, hm, hc, hw⟩ := h
  let T := univ.filter (fun e => v ∈ H.support e)
  have hd : vertexDeg H v = T.card := by rw [vertex_sum, mark_sum]
  rw [hd]
  calc
    (T.card : ℝ) = ∑ e ∈ T, ∑ M ∈ I, if e ∈ M then w M else 0 := by
      simp_rw [← sum_filter, hc]
      simp
    _ = ∑ M ∈ I, ∑ e ∈ T, if e ∈ M then w M else 0 := sum_comm
    _ ≤ ∑ M ∈ I, w M := by
      refine sum_le_sum fun M hM => ?_
      have ht : (T.filter (fun e => e ∈ M)).card ≤ 1 := by
        apply card_le_one.mpr
        intro e he f hf
        simp only [T, mem_filter, mem_univ, true_and] at he hf
        by_contra hn
        exact disjoint_left.mp ((hm M hM).1 e he.2 f hf.2 hn) he.1 hf.1
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left (hm M hM).2 (by exact_mod_cast ht)
    _ ≤ F := hw

theorem exact_of_degree (hd : HasMaxDegree H D) (hf : HasFractionalEdgeColoring H D) :
    HasExactFractionalChromaticIndex H D := by
  obtain ⟨v, hv⟩ := hd.2
  exact ⟨hf, fun _ h => by simpa only [hv] using fractional_degree h v⟩

/-- Merge equal matching rows by summing their weights. -/
theorem half_cover {I : Type*} [Fintype I] (p : I → E → Prop)
    (hm : ∀ i v, (∑ e, mark (v ∈ H.support e ∧ p i e)) ≤ 1)
    (hc : ∀ e, ∑ i, mark (p i e) = 2) (hi : Fintype.card I = 2 * D) :
    HasFractionalEdgeColoring H D := by
  classical
  let R := fun i => univ.filter (p i)
  let w := fun M : Finset E => ∑ i, if R i = M then (1 / 2 : ℝ) else 0
  let B := univ.image R
  have row (i : I) (T : Finset (Finset E)) :
      (∑ M ∈ T, if R i = M then (1 / 2 : ℝ) else 0) =
      if R i ∈ T then 1 / 2 else 0 := by simp
  refine ⟨B, w, ?_, ?_, ?_⟩
  · intro M hM
    obtain ⟨i, _, rfl⟩ := mem_image.mp hM
    refine ⟨?_, sum_nonneg fun _ _ => by split <;> norm_num⟩
    intro e he f hf hn
    exact (assignment_bound H (p i)).mp (hm i) e f hn
      (mem_filter.mp he).2 (mem_filter.mp hf).2
  · intro e
    unfold w
    rw [sum_comm]
    have hb (i : I) : R i ∈ B := mem_image_of_mem _ (mem_univ i)
    simp only [row, mem_filter, hb, true_and]
    have he (i : I) : (if e ∈ R i then (1 / 2 : ℝ) else 0) =
        (mark (p i e) : ℝ) * (1 / 2) := by
      by_cases h : p i e <;> simp [R, h]
    simp_rw [he]
    rw [← sum_mul, ← Nat.cast_sum, hc]
    norm_num
  · unfold w
    rw [sum_comm]
    have hb (i : I) : R i ∈ B := mem_image_of_mem _ (mem_univ i)
    simp only [row, hb, ite_true, sum_const, card_univ, nsmul_eq_mul, hi]
    push_cast
    linarith

def conflicts (H : MultiHypergraph V E) (e : E) : Finset E :=
  univ.filter fun f => f ≠ e ∧ ¬ Disjoint (H.support e) (H.support f)

theorem greedy_list {d : ℕ} (h : ∀ e, (conflicts H e).card ≤ d) :
    HasListEdgeColoring H (d + 1) := by
  intro L hl
  suffices ∀ S : Finset E, ∃ c : E → ℕ, (∀ e ∈ S, c e ∈ L e) ∧
      ∀ e ∈ S, ∀ f ∈ S, e ≠ f → c e = c f → Disjoint (H.support e) (H.support f) by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert e S he ih =>
    obtain ⟨c, hc, hp⟩ := ih
    have hn : ¬ L e ⊆ (conflicts H e).image c := by
      intro hs
      have hh := (card_le_card hs).trans (card_image_le.trans (h e))
      rw [hl] at hh
      omega
    obtain ⟨k, hk, hb⟩ := not_subset.mp hn
    have free (f : E) (hf : f ∈ S) (hcf : k = c f) :
        Disjoint (H.support e) (H.support f) := by
      by_contra hd
      exact hb (mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, (fun eq => he (eq ▸ hf)), hd⟩,
        hcf.symm⟩)
    refine ⟨fun x => if x = e then k else c x, ?_, ?_⟩
    · intro x hx
      dsimp only
      split
      · subst x; exact hk
      · exact hc x ((mem_insert.mp hx).resolve_left (by assumption))
    · intro x hx y hy hxy hcol
      simp only [mem_insert] at hx hy
      dsimp only at hcol
      split at hcol <;> split at hcol
      · grind
      · subst x; exact free y (by grind) hcol
      · subst y; exact (free x (by grind) hcol.symm).symm
      · exact hp x (by grind) y (by grind) hxy hcol

end Hypergraph

/-- A full parallel class gives witnesses for all smaller nonempty codegrees. -/
theorem saturated_support {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    {H : MultiHypergraph V E} {D k : ℕ} (hf : HasFractionalEdgeColoring H D)
    (S : Finset V) (hs : S.card = k) (hk : 1 ≤ k) (hd : D ≤ degOn H S) :
    HasMaxDegree H D ∧ (∀ j, 1 ≤ j → j ≤ k → HasCodegree H j D) ∧
    HasExactFractionalChromaticIndex H D := by
  have hv (v : V) : vertexDeg H v ≤ D := by exact_mod_cast fractional_degree hf v
  obtain ⟨v, hvs⟩ := card_pos.mp (show 0 < S.card by omega)
  have hm : HasMaxDegree H D :=
    ⟨hv, v, le_antisymm (hv v) (hd.trans (deg_mono (singleton_subset_iff.mpr hvs)))⟩
  refine ⟨hm, ?_, exact_of_degree hm hf⟩
  intro j hj hjk
  have upper (T : Finset V) (ht : T.card = j) : degOn H T ≤ D := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by omega)
    exact (deg_mono (singleton_subset_iff.mpr hx)).trans (hv x)
  obtain ⟨T, ht, hjt⟩ := Finset.exists_subset_card_eq (s := S) (show j ≤ S.card by omega)
  exact ⟨upper, T, hjt, le_antisymm (upper T hjt) (hd.trans (deg_mono ht))⟩

end KahnDisproof
