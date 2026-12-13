module

public import KahnDisproof.Construction

@[expose] public section

/-!
Six rounds per coordinate. Each of the three heavy labels appears
twice and each light job lies in two perfect matchings of its copy.
Every designated point is covered in every round before trimming.
The negative node with empty prescribed set survives the cutoff.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Gadget

open Ports Tests Petersen
variable {q : ℕ}

abbrev Round (q : ℕ) := Fin q × Fin 6

def tag : Fin 6 → Fin 3 := ![0,0,1,1,2,2]

theorem tag_twice : ∀ t, (univ.filter (fun m => tag m = t)).card = 2 := by decide
theorem tag_onto : ∀ t, ∃ m, tag m = t := by decide

def chooseLight (r : Round q) (l : Light q) :=
  mark (mode l = r.1 ∧ l.2 ∈ petersenMatching r.2)

def schedule (k : Keep q) (r : Round q) : Job k → Prop
  | .inl h => r.1 = h.2.1.val ∧ tag r.2 = h.2.2
  | .inr l => mode l = r.1 ∧ l.2 ∈ petersenMatching r.2

theorem two_rows (k : Keep q) (e : Job k) : ∑ r, mark (schedule k r e) = 2 := by
  rw [Fintype.sum_prod_type]
  rcases e with h | l
  · simp only [schedule, mark_and, ← mul_sum, ← sum_mul, mark_eq_sum, one_mul]
    rw [mark_sum, tag_twice]
  · simp only [schedule, mark_and, ← mul_sum, marginal, ← sum_mul]
    rw [sum_mark_eq]; simp

theorem chosen_bits (k : Keep q) (r : Round q) (n : N q) :
    bits k (schedule k r) n = mark (r.1 ∈ selected n ∧ k n = true) := by
  have hu : bits k (schedule k r) n ≤ 1 := by
    unfold bits
    apply (sum_at_most_one (fun g : Labels k n => schedule k r (.inl ⟨n,g⟩))).mpr
    rintro ⟨i,t⟩ ⟨j,u⟩ ⟨hi, ht⟩ ⟨hj, hu⟩
    exact Prod.ext (Subtype.ext (hi.symm.trans hj)) (ht.symm.trans hu)
  by_cases h : r.1 ∈ selected n ∧ k n = true
  · rw [mark_of h]
    apply le_antisymm hu
    let g : Labels k n := (⟨r.1,h⟩,tag r.2)
    have hp : schedule k r (.inl ⟨n,g⟩) := ⟨rfl,rfl⟩
    exact (le_of_eq (mark_of hp).symm).trans
      (one_term (fun x : Labels k n => mark (schedule k r (.inl ⟨n,x⟩))) g)
  · rw [mark_not h]
    unfold bits
    apply sum_eq_zero
    rintro ⟨i,t⟩ _
    apply mark_not
    rintro ⟨he,_⟩
    exact h (he.symm ▸ i.property)

theorem link_values (i : Fin q) (l : L q) :
    onNode i (left l) + onNode i (right (wire name) l) = 1 := by
  have hn : name (right (wire name) l).1 = name (left l).1 ∧
      (left l).2.2 = true ∧ (right (wire name) l).2.2 = false := by
    rcases l with ((⟨p,t⟩ | ⟨p,t⟩) | ⟨s,p⟩) <;>
      simp [left, right, wire_name]
  simp only [onNode, selected, mem_filter, mem_univ, true_and, hn.1, hn.2.1, hn.2.2, lit]
  by_cases h : i ∈ prescribed (name (left l).1) <;> simp [h]

theorem end_value (i : Fin q) (x : Endpoint q) :
    onNode i (readNode (endPort x)) = mark (i ∉ C x.1) := by
  unfold onNode selected
  apply mark_congr
  rw [mem_filter, and_iff_right (mem_univ _)]
  change (!decide (i ∈ C x.1)) = true ↔ _
  simp

theorem planted (r : Round q) (s : Site q) :
    load (onNode r.1) (chooseLight r) (.inl s) = 1 := by
  rcases s with l | (⟨w,t⟩ | x)
  · rw [link_load, link_values]
  · exact (eq_load _ _ w t).trans (partition _ _ _)
  · rw [show (Sum.inl (.inr (.inr x)) : KahnVert q) = ep x from rfl,
      ep_load, end_value]
    unfold chooseLight
    simp_rw [← mark_and]
    rw [Petersen.star x r.1 (fun e => e ∈ petersenMatching r.2), covers, mul_one, add_comm]
    exact mark_compl _

theorem schedule_site (k : Keep q) (r : Round q) (s : Site q) :
    (∑ e, mark (Sum.inl s ∈ (graph k).support e ∧ schedule k r e)) ≤ 1 := by
  rw [load_eq, ← planted r s]
  unfold load
  apply Nat.add_le_add _ le_rfl
  refine sum_le_sum fun n _ => ?_
  rw [chosen_bits, onNode]
  by_cases h : r.1 ∈ selected n
  · rw [mark_of h]; exact mark_le _
  · simp [h]

theorem schedule_ok (k : Keep q) (r : Round q) (v : KahnVert q) :
    (∑ e, mark (v ∈ (graph k).support e ∧ schedule k r e)) ≤ 1 := by
  rcases v with s | (p | t)
  · exact schedule_site k r s
  · rw [load_eq]
    simp [load, nStar, lightSupp, ep, extra, chosen_bits, mark_le]
  · rw [load_eq]
    unfold load
    rw [show nStar (.inr (.inr t)) = (∅ : Finset (N q)) from rfl, sum_empty, zero_add]
    change (∑ l, mark (extra t ∈ lightSupp l) * lamps k (schedule k r) l) ≤ 1
    simp only [extra_mem]
    calc
      _ ≤ ∑ l, mark (t = l) * 1 := sum_le_sum fun l _ => Nat.mul_le_mul_left _ (mark_le _)
      _ = 1 := by simp only [mul_one, sum_mark_eq]

theorem round_count (q : ℕ) : Fintype.card (Round q) = 2 * (3 * q) := by
  simp only [Round, Fintype.card_prod, Fintype.card_fin]
  omega

theorem fractional (k : Keep q) : HasFractionalEdgeColoring (graph k) (↑(3 * q : ℕ)) :=
  half_cover (schedule k) (schedule_ok k) (two_rows k) (round_count q)

theorem fractional_restrict (k : Keep q) (P : Job k → Prop) [DecidablePred P] :
    HasFractionalEdgeColoring (restrict (graph k) P) (↑(3 * q : ℕ)) := by
  refine half_cover (H := restrict (graph k) P) (I := Round q)
    (fun r e => schedule k r e.val) ?_ (fun e => two_rows k e.val) (round_count q)
  intro r
  apply (assignment_bound (restrict (graph k) P) (fun e => schedule k r e.val)).mpr
  intro e f hne hp hq
  exact (assignment_bound (graph k) (schedule k r)).mp (schedule_ok k r) e.val f.val
    (fun h => hne (Subtype.ext h)) hp hq

theorem designated_degree (s : Site q) :
    vertexDeg (graph (full q)) (.inl s) = 3 * q := by
  let k := full q
  have he (r : Round q) :
      ∑ e, mark (Sum.inl s ∈ (graph k).support e ∧ schedule k r e) = 1 := by
    rw [load_eq]
    have hb : bits k (schedule k r) = onNode r.1 := by
      funext n
      rw [chosen_bits]
      simp [k, full, onNode]
    rw [hb]
    exact planted r s
  have ht := sum_congr (rfl : (univ : Finset (Round q)) = univ) fun r _ => he r
  rw [sum_comm, sum_const, smul_eq_mul, card_univ, round_count, mul_one] at ht
  simp only [mark_and, ← mul_sum, two_rows, ← sum_mul, ← vertex_sum] at ht
  change vertexDeg (graph k) (.inl s) = _
  omega

def retained (k : Keep q) := ∀ n, selected n = univ → k n = true

def witnessNode (q : ℕ) : N q := (((fun _ => 1), .inr 0),0,false)

theorem witness_all (q : ℕ) : selected (witnessNode q) = univ := by
  ext i
  simp only [selected, mem_filter, mem_univ, true_and, iff_true]
  change (!decide (i ∈ C (fun _ : Fin q => 1))) = true
  simp

theorem witness_size (k : Keep q) (h : retained k) :
    Fintype.card (Labels k (witnessNode q)) = 3 * q := by
  rw [group_size, ite_eq_left (h _ (witness_all q)), witness_all, card_univ, Fintype.card_fin]

theorem parallel_lower {E : Type} [Fintype E] (H : MultiHypergraph (KahnVert q) E)
    (k : Keep q) (h : retained k) (f : Labels k (witnessNode q) → E)
    (hf : Function.Injective f) (hs : ∀ g, H.support (f g) = nodeSupp (witnessNode q)) :
    3 * q ≤ degOn H (nodeSupp (witnessNode q)) := by
  classical
  rw [← witness_size k h, ← card_univ, ← card_image_of_injective _ hf]
  refine card_le_card fun e he => ?_
  obtain ⟨g,_,rfl⟩ := mem_image.mp he
  exact mem_filter.mpr ⟨mem_univ _, by simp [hs g]⟩

theorem parameters (k : Keep q) (h : retained k) :
    HasMaxDegree (graph k) (3*q) ∧ HasCodegree (graph k) 2 (3*q) ∧
      HasCodegree (graph k) 3 (3*q) ∧
      HasExactFractionalChromaticIndex (graph k) (↑(3*q : ℕ)) := by
  have hd := parallel_lower (graph k) k h (fun g => .inl ⟨witnessNode q,g⟩)
    (fun _ _ he => eq_of_heq (Sigma.mk.inj (Sum.inl.inj he)).2) (fun _ => rfl)
  obtain ⟨hm,hc,hf⟩ := saturated_support (fractional k) _ (node_size _) (by decide) hd
  exact ⟨hm,hc 2 (by decide) (by decide), hc 3 (by decide) le_rfl,hf⟩

end KahnDisproof.Gadget
