module

public import KahnDisproof.CubicLists

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Cubic
open Ports

variable {n b r : ℕ} {π : Net n} {S : Fin n → Half b} {T : Half b} {A : Use n b}

def diff (F P : Finset (U b)) :=
  ∑ i, mark (mark (i ∈ F) ≠ mark (i ∈ P))

theorem card_diff (F P : Finset (U b)) :
    F.card ≤ P.card + diff F P ∧ P.card ≤ F.card + diff F P := by
  unfold diff
  rw [← mark_mem_sum F,← mark_mem_sum P,← sum_add_distrib,← sum_add_distrib]
  constructor <;> refine sum_le_sum fun i _ => ?_ <;>
    by_cases hf : i ∈ F <;> by_cases hp : i ∈ P <;> simp [hf,hp]

theorem tests {F C : Finset (U b)} (hd : Disjoint F C) (P Q : Finset (U b)) :
    (F ∩ Q).card ≤ (P ∩ Q).card + diff C Pᶜ ∧
    (F ∩ Q).card + (P ∩ Q).card ≤ Q.card + diff C P := by
  unfold diff
  rw [← mark_mem_sum (F ∩ Q),← mark_mem_sum (P ∩ Q),← mark_mem_sum Q]
  constructor
  · rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hf : i ∈ F
    · have hc : i ∉ C := fun hi => disjoint_left.mp hd hf hi
      by_cases hp : i ∈ P <;> by_cases hq : i ∈ Q <;> simp [hf,hc,hp,hq]
    · simp [hf]
  · rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hf : i ∈ F
    · have hc : i ∉ C := fun hi => disjoint_left.mp hd hf hi
      by_cases hp : i ∈ P <;> by_cases hq : i ∈ Q <;> simp [hf,hc,hp,hq]
    · by_cases hp : i ∈ P <;> by_cases hq : i ∈ Q <;> simp [hf,hp,hq]

def counts (A : Use n b) (c : Bool) (i : U b) (x : Node (Fin n)) :=
  mark (i ∈ A c (node c x.1 x.2.1 x.2.2))

theorem pair_sum {F G : Finset (U b)} (h : Disjoint F G) (i : U b) :
    mark (i ∈ F) + mark (i ∈ G) ≤ 1 := by
  by_cases hf : i ∈ F
  · have hg : i ∉ G := fun hi => disjoint_left.mp h hf hi
    simp [hf,hg]
  · rw [mark_not hf,zero_add]; exact mark_le _

theorem links (ha : Selection π S T r A) (c : Bool) (i : U b) (j : Fin n) :
    sound (counts A c i) j := by
  intro t
  constructor
  · exact pair_sum (ha.sep c _ _ (edge π (j,some (c,t)) none)) i
  · have h := edge π (j,some (c,advance t)) (some c)
    rw [along,prev_next] at h
    exact pair_sum (ha.sep c _ _ h) i

theorem misses (ha : Selection π S T r A) (c : Bool) (j : Fin n) :
    (∑ i, errors (counts A c i) j) ≤ 68 * r := by
  have pay (t u : Fin 17)
      (he : ∀ i, counts A c i (j,t,true) + counts A c i (j,u,false) ≤ 1) :
      (∑ i, (1 - (counts A c i (j,t,true) + counts A c i (j,u,false)))) ≤ 2*r := by
    have h := sum_congr (rfl : (univ : Finset (U b)) = univ)
      fun i _ => Nat.sub_add_cancel (he i)
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      mul_one] at h
    have hc (x : Fin 17) (s : Bool) :
        (∑ i, counts A c i (j,x,s)) = (A c (node c j x s)).card := mark_mem_sum _
    rw [hc,hc] at h
    have h₁ := (ha.quota c j t true).2
    have h₂ := (ha.quota c j u false).2
    omega
  have h₁ := sum_le_sum (s := univ) fun t _ =>
    pay t t (fun i => (links ha c i j t).1)
  have h₂ := sum_le_sum (s := univ) fun t _ =>
    pay (advance t) t (fun i => (links ha c i j t).2)
  rw [sum_comm,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₁ h₂
  unfold errors
  rw [sum_add_distrib]
  omega

theorem decode (hex : Escapes π) (ha : Selection π S T r A) (c : Bool) :
    ∃ (P : Finset (U b)) (e : Fin n → ℕ), (∑ j, e j) ≤ 612*n*r ∧
      ∀ j, diff (A c (node c j 0 true)) P ≤ e j ∧
        diff (A c (node c j 0 false)) Pᶜ ≤ e j := by
  have one (i : U b) : ∃ z : Bool, ∀ s : Fin n → Bool,
      (∑ j, mark (counts A c i (j,0,s j) ≠ mark (lit z (s j) = true))) ≤
        9 * ∑ j, errors (counts A c i) j := by
    apply sharp_local π hex _ (links ha c i)
    intro k j
    have h := edge π (j,some (c,k.succ)) (some (!c))
    rw [across] at h
    exact ⟨k.succ,(shift k).succ,pair_sum (ha.sep c _ _ h) i⟩
  choose z hz using one
  let P := univ.filter fun i => z i = true
  let d := fun j (s : Bool) => diff (A c (node c j 0 s)) (if s then P else Pᶜ)
  let s := fun j => decide (d j false ≤ d j true)
  refine ⟨P,fun j => d j (s j),?_,?_⟩
  · have point (j) : d j (s j) =
        ∑ i, mark (counts A c i (j,0,s j) ≠ mark (lit (z i) (s j) = true)) := by
      refine sum_congr rfl fun i _ => ?_
      cases s j <;> simp [P,counts,lit]
    simp_rw [point]
    rw [sum_comm]
    apply (sum_le_sum (s := univ) fun i _ => hz i s).trans
    rw [← mul_sum,sum_comm]
    have he := sum_le_sum (s := univ) fun j _ => misses ha c j
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
    linarith only [he]
  · intro j
    change d j true ≤ d j (s j) ∧ d j false ≤ d j (s j)
    by_cases h : d j false ≤ d j true
    · rw [show s j = true from decide_eq_true h]
      exact ⟨le_rfl,h⟩
    rw [show s j = false from decide_eq_false h]
    exact ⟨le_of_not_ge h,le_rfl⟩

theorem observed (ha : Selection π S T r A) (c : Bool) (j : Fin n) (s : Bool) :
    Disjoint (A c (test j s)) (A c (node c j 0 (!s))) := by
  cases s
  · have h := edge π (j,some (c,0)) (some (!c))
    rw [testIn] at h
    exact ha.sep c _ _ h.symm
  · have h := edge π (j,none) (some (!c))
    rw [testOut] at h
    exact ha.sep c _ _ h

end KahnDisproof.Cubic
