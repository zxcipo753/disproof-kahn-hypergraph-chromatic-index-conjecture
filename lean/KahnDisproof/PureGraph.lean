module

public import KahnDisproof.Moment
public import KahnDisproof.Palette
public import KahnDisproof.SharpPorts

@[expose] public section

/-!
Use four coordinates per unit of demand. Each retained label has four
distinct selecting coordinates, giving a deterministic quarter cover.
All twenty-five port positions of the original gadget are kept. Only
the links and the five equations of each word are charged for holes.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Pure
open Gadget Ports Tests

variable {q D a : ℕ}

def copies (D : ℕ) (n : N q) :=
  if D ≤ 8 * ((selected n).card / 4) then (selected n).card / 4 else 0

def waste (D : ℕ) (n : N q) := (selected n).card - 4 * copies D n

abbrev Label (D : ℕ) (n : N q) := Fin (copies D n)
abbrev Work (D q : ℕ) := Σ n : N q, Label D n

def system (D q : ℕ) : MultiHypergraph (KahnVert q) (Work D q) :=
  ⟨fun e => nodeSupp e.1⟩

theorem available (D : ℕ) (n : N q) : 4 * copies D n ≤ (selected n).card := by
  unfold copies; split <;> omega

theorem mult (e : Work D q) : copies D e.1 ≤ supportMultiplicity (system D q) e := by
  let f := fun j : Label D e.1 => (⟨e.1,j⟩ : Work D q)
  have hi : Function.Injective f := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  have hc : copies D e.1 = (univ.image f).card := by
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  rw [hc]
  refine card_le_card fun x hx => ?_
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact mem_filter.mpr ⟨mem_univ _,rfl⟩

theorem heavy (e : Work D q) : D ≤ 8 * supportMultiplicity (system D q) e := by
  apply le_trans _ (Nat.mul_le_mul_left 8 (mult e))
  have h := e.2.isLt
  change e.2.val < copies D e.1 at h
  unfold copies at h ⊢
  split_ifs at h ⊢ <;> omega

theorem incidence (D : ℕ) (v : KahnVert q) :
    ((univ.image (system D q).support).filter (fun S => v ∈ S)).card ≤ 4 := by
  apply le_trans _ ((show ((nStar v).image nodeSupp).card ≤ _ from card_image_le).trans
    (star_bound v))
  apply card_le_card
  intro S h
  obtain ⟨hi,hv⟩ := mem_filter.mp h
  obtain ⟨e,_,rfl⟩ := mem_image.mp hi
  exact mem_image.mpr ⟨e.1,(node_mem v _).mp hv,rfl⟩

theorem packed (D : ℕ) (n : N q) :
    Nonempty ((Label D n × Fin 4) ↪ ↥(selected n)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin, mul_comm]
  exact available D n

def pack (D : ℕ) (n : N q) := Classical.choice (packed D n)

theorem selected_unique (i : Fin q) (v : KahnVert q) (n m : N q)
    (hn : v ∈ nodeSupp n) (hm : v ∈ nodeSupp m)
    (hi : i ∈ selected n) (hj : i ∈ selected m) : n = m := by
  let r : Round q := (i,0)
  let h : Heavy (full q) := ⟨n,⟨i,hi,rfl⟩,tag 0⟩
  let k : Heavy (full q) := ⟨m,⟨i,hj,rfl⟩,tag 0⟩
  have hh : schedule (full q) r (.inl h) := ⟨rfl,rfl⟩
  have hk : schedule (full q) r (.inl k) := ⟨rfl,rfl⟩
  have he := (sum_at_most_one _).mp (schedule_ok (full q) r v)
    (.inl h) (.inl k) ⟨hn,hh⟩ ⟨hm,hk⟩
  exact congrArg Sigma.fst (Sum.inl.inj he)

theorem fractional (hq : q = 4 * D) : HasFractionalEdgeColoring (system D q) D := by
  let indices := fun e : Work D q =>
    univ.image (fun t => (pack D e.1 (e.2,t)).val)
  refine quarter_cover (fun i : Fin q => fun e => i ∈ indices e) ?_ ?_
    ((Fintype.card_fin q).trans hq)
  · intro i v
    apply (sum_at_most_one _).mpr
    rintro ⟨n,j⟩ ⟨m,k⟩ ⟨hn,hi⟩ ⟨hm,hk⟩
    obtain ⟨s,_,hs⟩ := mem_image.mp hi
    obtain ⟨t,_,ht⟩ := mem_image.mp hk
    change (pack D n (j,s)).val = i at hs
    change (pack D m (k,t)).val = i at ht
    have he := selected_unique i v n m hn hm
      (hs ▸ (pack D n (j,s)).property) (ht ▸ (pack D m (k,t)).property)
    subst m
    exact congrArg (Sigma.mk n) (congrArg Prod.fst
      ((pack D n).injective (Subtype.ext (hs.trans ht.symm))))
  · intro e
    have hi : Function.Injective (fun t => (pack D e.1 (e.2,t)).val) :=
      fun _ _ h => congrArg Prod.snd ((pack D e.1).injective (Subtype.ext h))
    rw [mark_mem_sum, card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem parameters (hq : q = 4 * D) :
    HasMaxDegree (system D q) D ∧ HasExactFractionalChromaticIndex (system D q) D := by
  have hw : copies D (witnessNode q) = D := by
    rw [copies,witness_all,card_univ,Fintype.card_fin]
    split <;> omega
  let f := fun j : Label D (witnessNode q) => (⟨witnessNode q,j⟩ : Work D q)
  have hi : Function.Injective f := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  have hc : (univ.image f).card = D := by
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin,hw]
  have hd : D ≤ degOn (system D q) (nodeSupp (witnessNode q)) := by
    apply hc.ge.trans
    refine card_le_card fun x hx => ?_
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,Subset.rfl⟩
  obtain ⟨hm,_,hf⟩ := saturated_support (fractional hq) _ (node_size _) (by decide) hd
  exact ⟨hm,hf⟩

abbrev Probe (q : ℕ) := L q ⊕ Eqn q

def site : Probe q → KahnVert q
  | .inl l => .inl (.inl l)
  | .inr e => eqPt e

theorem probes (q : ℕ) : Fintype.card (Probe q) = 1255 * 4 ^ q := by
  simp only [Probe,L,Link,Port,Slot,Eqn,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,word_card]
  ring

theorem ideal (s : Probe q) : (∑ n ∈ nStar (site s), (selected n).card) = q := by
  have ht (i : Fin q) : ∑ n ∈ nStar (site s), onNode i n = 1 := by
    rcases s with l | ⟨w,r⟩
    · simp [site,nStar,lr_ne,link_values]
    · exact partition _ _ _
  have h := sum_congr (rfl : (univ : Finset (Fin q)) = univ) fun i _ => ht i
  rw [sum_comm, sum_const, card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  simpa only [onNode,mark_mem_sum] using h

theorem charge (D : ℕ) (q : ℕ) :
    (∑ s : Probe q, ∑ n ∈ nStar (site s), waste D n) ≤ 3 * ∑ n : N q, waste D n := by
  have hrow (s : Probe q) := sum_on (nStar (site s)) (waste D)
  simp_rw [← hrow]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [← sum_mul]
  apply Nat.mul_le_mul_right
  simp_rw [← node_mem]
  have hi : Function.Injective (site (q := q)) := by
    rintro (s|s) (t|t) <;> simp [site,eqPt]
  rw [mark_sum, ← card_image_of_injective _ hi, ← node_size n]
  refine card_le_card fun v hv => ?_
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
  exact (mem_filter.mp hs).2

def bit (c : Work D q → Fin a) (t : Fin a) (n : N q) :=
  ∑ j : Label D n, mark (c ⟨n,j⟩ = t)

def valid (b : N q → ℕ) := ∀ s : Probe q, (∑ n ∈ nStar (site s), b n) ≤ 1

def holes (b : N q → ℕ) := ∑ s : Probe q, (1 - ∑ n ∈ nStar (site s), b n)

theorem admissible {c : Work D q → Fin a}
    (hc : ∀ e f, e ≠ f → c e = c f → Disjoint (nodeSupp e.1) (nodeSupp f.1))
    (t : Fin a) : valid (bit c t) := by
  intro s
  have h := (assignment_bound (system D q) (fun e => c e = t)).mpr
    (fun e f hn he hf => hc e f hn (he.trans hf.symm)) (site s)
  rw [Fintype.sum_sigma] at h
  change (∑ n, ∑ j : Label D n, mark (site s ∈ nodeSupp n ∧ c ⟨n,j⟩ = t)) ≤ 1 at h
  rw [← sum_on (nStar (site s)) (bit c t)]
  simpa only [node_mem,mark_and,← mul_sum,bit] using h

theorem total_bit (c : Work D q → Fin a) (n : N q) :
    ∑ t, bit c t n = copies D n := by
  unfold bit
  rw [sum_comm]
  simp only [sum_mark_eq,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_one]

theorem holes_budget (hq : q = 4 * D) {c : Work D q → Fin a}
    (hc : ∀ t, valid (bit c t)) :
    4 * (∑ t, holes (bit c t)) + (1255 * 4 ^ q) * (4 * D) ≤
      (1255 * 4 ^ q) * (4 * a) + 3 * ∑ n : N q, waste D n := by
  have one (s : Probe q) :
      4 * (∑ t, (1 - ∑ n ∈ nStar (site s), bit c t n)) + 4 * D =
        4 * a + ∑ n ∈ nStar (site s), waste D n := by
    have he := sum_congr (rfl : (univ : Finset (Fin a)) = univ) fun t _ =>
      Nat.sub_add_cancel (hc t s)
    rw [sum_add_distrib, sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at he
    have hswap : (∑ t, ∑ n ∈ nStar (site s), bit c t n) =
        ∑ n ∈ nStar (site s), copies D n := by rw [sum_comm]; simp_rw [total_bit]
    rw [hswap] at he
    have hd : (∑ n ∈ nStar (site s), (4 * copies D n + waste D n)) = q := by
      simp_rw [waste,Nat.add_sub_of_le (available D _)]
      exact ideal s
    rw [sum_add_distrib,← mul_sum] at hd
    omega
  have ht := sum_congr (rfl : (univ : Finset (Probe q)) = univ) fun s _ => one s
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_comm,sum_const,sum_const,card_univ,
    probes,smul_eq_mul,smul_eq_mul] at ht
  unfold holes
  rw [ht]
  exact Nat.add_le_add_left (charge _ _) _

end KahnDisproof.Pure
