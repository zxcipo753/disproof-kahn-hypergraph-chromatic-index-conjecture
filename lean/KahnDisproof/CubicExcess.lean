module

public import KahnDisproof.CubicDecode

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Cubic

variable {n b r : ℕ} {π : Net n} {S : Fin n → Half b} {T : Half b} {A : Use n b}

theorem balanced (hn : 0 < n) (ha : Selection π S T r A) (hr : 1802*r ≤ b)
    (P : Finset (U b)) (e : Fin n → ℕ) (he : (∑ j, e j) ≤ 612*n*r)
    (hp : ∀ j, diff (A true (node true j 0 true)) P ≤ e j) : Balanced P := by
  have bound (j) : b ≤ P.card + (e j + r) ∧ P.card ≤ b + e j := by
    have h₁ := ha.quota true j 0 true
    have h₂ := card_diff (A true (node true j 0 true)) P
    have h₃ := hp j
    omega
  have h₁ := sum_le_sum (s := univ) fun j _ => (bound j).1
  have h₂ := sum_le_sum (s := univ) fun j _ => (bound j).2
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₁ h₂
  have h₃ := Nat.mul_le_mul_left n hr
  have h₄ := Nat.zero_le (n*r)
  constructor <;> apply Nat.le_of_mul_le_mul_left _ hn <;> linarith only [h₁,h₂,h₃,h₄,he]

theorem discrepancy (ha : Selection π S T r A) (j : Fin n) (P Q : Finset (U b))
    (e f : ℕ) (hp : diff (A true (node true j 0 true)) P ≤ e ∧
      diff (A true (node true j 0 false)) Pᶜ ≤ e)
    (hq : diff (A false (node false j 0 true)) Q ≤ f ∧
      diff (A false (node false j 0 false)) Qᶜ ≤ f) :
    |hit P (S j) + (hit Q T - b)| ≤ (↑(r + e + f : ℕ) : ℝ) := by
  have lo : b ≤ (P ∩ (S j).val).card + (Q ∩ T.val).card + (r + e + f) := by
    have h₁ := (tests (observed ha true j true) P (S j).val).1
    have h₂ := (tests (observed ha false j true) Q T.val).1
    have h₃ := ha.readout j true
    simp only [Bool.not_true] at h₁ h₂
    omega
  have hi : (P ∩ (S j).val).card + (Q ∩ T.val).card ≤ b + (r + e + f) := by
    have h₁ := (tests (observed ha true j false) P (S j).val).2
    have h₂ := (tests (observed ha false j false) Q T.val).2
    have h₃ := ha.readout j false
    simp only [Bool.not_false,size] at h₁ h₂
    omega
  have h₁ : (b : ℝ) ≤ hit P (S j) + hit Q T + ↑(r+e+f : ℕ) := by
    unfold hit; exact_mod_cast lo
  have h₂ : hit P (S j) + hit Q T ≤ (b : ℝ) + ↑(r+e+f : ℕ) := by
    unfold hit; exact_mod_cast hi
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem excess (hb : 1 ≤ b) (hn : 0 < n) (hex : Escapes π) (hs : Good S)
    (ha : Selection π S T r A) : Real.sqrt b / 36020 ≤ (r : ℝ) := by
  by_contra! h
  have h₀ : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hsq : Real.sqrt b ≤ (b : ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
  have hr : 1802*r ≤ b := by
    exact_mod_cast (show (1802 : ℝ)*r ≤ b by linarith [Nat.cast_nonneg (α := ℝ) r])
  obtain ⟨P,e,he,hp⟩ := decode hex ha true
  obtain ⟨Q,f,hf,hq⟩ := decode hex ha false
  have hbal := balanced hn ha hr P e he (fun j => (hp j).1)
  have h₁ := hs P hbal (hit Q T - b)
  rw [Fintype.card_fin] at h₁
  have h₂ := sum_le_sum (s := univ) fun j _ =>
    discrepancy ha j P Q (e j) (f j) (hp j) (hq j)
  have h₃ : (∑ j, (r + e j + f j)) ≤ 1801*n*r := by
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    linarith only [he,hf,Nat.zero_le (n*r)]
  rw [← Nat.cast_sum] at h₂
  have h₄ := h₂.trans (Nat.cast_le.mpr h₃)
  push_cast at h₄
  linarith only [h₁,h₄,mul_lt_mul_of_pos_left h (by positivity : 0 < (n : ℝ))]

theorem no_selection (hb : 1 ≤ b) (hn : 0 < n) (hex : Escapes π) (hs : Good S)
    (T : Half b) (hr : (r : ℝ) < Real.sqrt b / 36020) :
    ¬ ∃ C : Vtx n → Finset ℕ, (∀ v, C v ⊆ lists S T r v ∧ (C v).card = b) ∧
      ∀ v w, (graph π).Adj v w → Disjoint (C v) (C w) := by
  rintro ⟨C,hc,hp⟩
  exact hr.not_ge (excess hb hn hex hs (extract S T r π C hc hp))

theorem fold_bound (hb : 1 ≤ b) (hn : 0 < n) (hex : Escapes π) (hs : Good S)
    (a : ℕ) (ha : FoldList (graph π) b a) :
    2 * (b : ℝ) + Real.sqrt b / 36020 ≤ (a : ℝ) := by
  let j : Fin n := ⟨0,hn⟩
  let x : X n := (j,none)
  obtain ⟨C,hc,hp⟩ := ha (fun _ => range a) (fun _ => card_range _)
  have h₁ : 2*b ≤ a := by
    have he := edge π x none
    have hh := card_le_card (union_subset (hc (L x)).1 (hc (R (perm π none x))).1)
    rw [card_union_of_disjoint (hp _ _ he),(hc _).2,(hc _).2,card_range,← two_mul] at hh
    exact hh
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h₁
  push_cast
  apply add_le_add le_rfl
  by_contra! hr
  exact no_selection hb hn hex hs (S j) hr (ha _ (list_size S (S j) r))

theorem distinct (hb : 1 ≤ b) (hn : 0 < n) (hex : Escapes π) (hs : Good S) :
    DistinctFailure (jobs π b) := by
  let j : Fin n := ⟨0,hn⟩
  let r := ⌊Real.sqrt b / 40000⌋₊
  let B := lists S (S j) r
  have hr : (r : ℝ) < Real.sqrt b / 36020 := by
    apply (Nat.floor_le (by positivity : 0 ≤ Real.sqrt b / 40000)).trans_lt
    linarith only [show 0 < Real.sqrt b by positivity]
  have hB (v) : (B v).card = 2*b+r := list_size _ _ _ v
  have emb (v) : Nonempty (Fin b ↪ ↥(B v)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,Fintype.card_coe,hB]; omega
  let del := fun v => (emb v).some
  let A := fun e : Job n b => (B e.1).erase (del e.1 e.2).val
  refine ⟨A,?_,?_,?_,?_⟩
  · intro e
    exact (card_erase_of_mem (del e.1 e.2).property).trans (by rw [hB])
  · intro v i k h
    apply (del v).injective
    apply Subtype.ext
    by_contra hn'
    have hm : (del v i).val ∈ A (v,k) := mem_erase.mpr ⟨hn',(del v i).property⟩
    rw [show A (v,k) = A (v,i) from h.symm] at hm
    exact notMem_erase _ _ hm
  · change _ ≤ (↑(2*b+r-1 : ℕ) : ℝ) + 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    have h : Real.sqrt b / 40000 < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h]
  · rintro ⟨f,hf,hp⟩
    exact no_selection hb hn hex hs (S j) hr
      (project π B f (fun e => (mem_erase.mp (hf e)).2) hp)

theorem existence : SpecGate.kahn_cubic_expander_list_excess := by
  intro b hb n h _X
  have hn : 0 < n := by
    rcases h with h' | h'
    · rw [h']; exact Nat.choose_pos (by omega)
    · omega
  obtain ⟨π,hπ⟩ := Escape.exists_tuple (Fin n)
  obtain ⟨S,hs⟩ := family hb h
  have hl := fold_bound (π := π) hb hn hπ hs
  refine ⟨graph π,Classical.decRel _,Point n,inferInstance,inferInstance,jobs π b,
    fun _ _ he => he.1,degree π,expand π hπ,triples π b,maximum π hn b,copies π,
    fun e g _ => conflict π e g,ordinary π b,fun _ => color_max (maximum π hn b),
    fractional π hn b,fun _ => fold_of_list π,hl,fun a ha => hl a (fold_of_list π ha),
    fun _ => distinct (π := π) hb hn hπ hs⟩

end KahnDisproof.Cubic
