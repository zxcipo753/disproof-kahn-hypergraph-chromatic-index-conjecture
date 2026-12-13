module

public import KahnDisproof.PureGraph

@[expose] public section

/-!
Loss is measured in quarters of a label. Rounding costs at most three
quarters. In the deletion range the scaled squared deviation pays for
the entire deleted amount.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Pure
open Gadget Tests Ports

variable {D q : ℕ}

theorem loss_one (hD : 64 ≤ D) (hq : q = 4 * D)
    (s : Slot) (t : Fin 17) (b : Bool) :
    (∑ w : Word q, waste D ((w,s),t,b)) ≤ 11 * 4 ^ q := by
  let f := coefficient s b
  have hp : (0 : ℚ) < D := by exact_mod_cast (show 0 < D by omega)
  have each (w : Word q) :
      2 * (D : ℚ) * (waste D ((w,s),t,b) : ℚ) ≤
        6 * D + (4 * ((positions w f).card : ℚ) - q * mass f) ^ 2 := by
    let k := (positions w f).card
    rw [waste,copies,selected_eq]
    change 2 * (D : ℚ) * ((k - 4 * (if D ≤ 8 * (k / 4) then k / 4 else 0) : ℕ) : ℚ) ≤
      6 * D + (4 * (k : ℚ) - q * mass f) ^ 2
    split
    · have hr : ((k - 4 * (k / 4) : ℕ) : ℚ) ≤ 3 := by
        exact_mod_cast (show k - 4 * (k / 4) ≤ 3 by omega)
      nlinarith [sq_nonneg (4 * (k : ℚ) - q * mass f)]
    · rw [mul_zero,Nat.sub_zero]
      have hk : 3 * (k : ℚ) ≤ 2 * D := by exact_mod_cast (show 3 * k ≤ 2 * D by omega)
      have hm : (q : ℚ) ≤ q * mass f :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) (mass_lower _ _)
      have hq' : (q : ℚ) = 4 * D := by exact_mod_cast hq
      have ha : 4 * (D : ℚ) / 3 ≤ q * mass f - 4 * k := by linarith
      have hs := pow_le_pow_left₀ (by positivity) ha 2
      nlinarith [mul_le_mul_of_nonneg_left hk hp.le]
  have ht := sum_le_sum (s := univ) fun w _ => each w
  rw [← mul_sum,← Nat.cast_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    word_card,Nat.cast_pow,Nat.cast_ofNat] at ht
  have hvar := variance f q
  rw [hq, Nat.cast_mul,Nat.cast_ofNat] at hvar ht
  subst q
  have hx : ((∑ w : Word (4 * D), waste D ((w,s),t,b) : ℕ) : ℚ) ≤
      11 * (4 : ℚ) ^ (4 * D) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [ht,hvar]
  exact_mod_cast hx

theorem loss_all (hD : 64 ≤ D) (hq : q = 4 * D) :
    (∑ n : N q, waste D n) ≤ 9350 * 4 ^ q := by
  have h := sum_le_sum (s := (univ : Finset Slot)) fun s _ =>
    sum_le_sum (s := (univ : Finset (Fin 17 × Bool))) fun t _ => loss_one hD hq s t.1 t.2
  have hswap (s : Slot) :
      (∑ u : Fin 17 × Bool, ∑ w : Word q, waste D ((w,s),u.1,u.2)) =
        ∑ w : Word q, ∑ u : Fin 17 × Bool, waste D ((w,s),u) := sum_comm
  simp only [hswap, sum_const, smul_eq_mul, card_univ, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, Slot, Fintype.card_sum] at h
  rw [sum_comm] at h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact h.trans (by omega)

def observe (w : Word q) : N q := readNode (w,.inl 6)

theorem observed_size (w : Word q) :
    (selected (observe w)).card = ∑ i : Fin q, mark (i ∉ A w) := by
  rw [← mark_mem_sum]
  refine sum_congr rfl fun i _ => mark_congr ?_
  simp only [selected, mem_filter, mem_univ, true_and]
  change (!decide (i ∈ A w)) = true ↔ _
  simp

theorem observed_le (b : N q → ℕ) (h : valid b) (w : Word q) : b (observe w) ≤ 1 := by
  have hh := h (.inr (w,1))
  apply le_trans _ hh
  change b (observe w) ≤ ∑ n ∈ row w 1, b n
  exact single_le_sum (f := b) (fun _ _ => Nat.zero_le _)
    (mem_image.mpr ⟨6,by decide,rfl⟩)

theorem decode_rows (b : N q → ℕ) (h : valid b) :
    ∃ val : Var q → Bool, (∑ p, mismatch b val p) ≤ 9 * holes b ∧
      (∑ w, bad (readX val) w) ≤ 9 * holes b := by
  have hl (l : L q) : b (left l) + b (right (wire name) l) ≤ 1 := by
    simpa [site,nStar,lr_ne] using h (.inl l)
  have he (l : L q) :
      1 - (∑ n ∈ nStar (site (.inl l)), b n) = gap name b l := by
    simp [site,nStar,lr_ne,gap]
  have hh : holes b = (∑ l, gap name b l) +
      (∑ w, ∑ r, (1 - ∑ n ∈ row w r, b n)) := by
    unfold holes
    rw [Fintype.sum_sum_type]
    simp_rw [he]
    exact congrArg ((∑ l, gap name b l) + ·)
      (Fintype.sum_prod_type (fun e : Eqn q => 1 - ∑ n ∈ nStar (site (.inr e)), b n))
  obtain ⟨val,hv⟩ := sharp_decode name b hl polarity
  change (∑ p, mismatch b val p) ≤ _ at hv
  refine ⟨val,by omega,?_⟩
  have hw (w : Word q) : bad (readX val) w ≤
      (∑ r, (1 - ∑ n ∈ row w r, b n)) + ∑ s, mismatch b val (w,s) := by
    by_cases hz : (∑ r, (1 - ∑ n ∈ row w r, b n)) + (∑ s, mismatch b val (w,s)) = 0
    · have ht (r : Fin 5) : ∑ n ∈ row w r, b n = 1 := by
        have hs : (∑ n ∈ row w r, b n) ≤ 1 := h (.inr (w,r))
        have hr := sum_zero_at ((zeros hz).1) r
        omega
      rw [pass w b val ht (sum_zero_at ((zeros hz).2))]
      exact Nat.zero_le _
    · exact (mark_le _).trans (by omega)
  apply (sum_le_sum (s := univ) fun w _ => hw w).trans
  rw [sum_add_distrib]
  rw [Fintype.sum_prod_type (mismatch b val)] at hv
  omega

def predict (i : Option (Fin q)) (S : Mask q) :=
  mark (∀ j, i = some j → j ∉ S)

theorem decoder (b : N q → ℕ) (h : valid b) :
    ∃ i : Option (Fin q), (∑ w, mark (b (observe w) ≠ predict i (A w))) ≤
      216 * holes b := by
  obtain ⟨val,hv,hf⟩ := decode_rows b h
  by_cases hs : 24 * (∑ w, bad (readX val) w) < 4 ^ q
  · obtain ⟨g,hg,he,_⟩ := stability (readX val) hs
    obtain ⟨i,hi⟩ : ∃ i, ∀ S, predict i S = mark ((!g S) = true) := by
      rcases hg with hz | ⟨i,hi⟩
      · exact ⟨none, fun S => by simp [predict,hz]⟩
      · exact ⟨some i, fun S => by simp [predict,hi]⟩
    have ha : (∑ w, mark (readX val (A w) ≠ g (A w))) ≤ ∑ w, bad (readX val) w := by
      rw [word_sum (fun S _ => mark (readX val S ≠ g S))]
      simpa only [sum_const,card_univ,mask_card,smul_eq_mul,← mul_sum] using he
    refine ⟨i,?_⟩
    have one (w : Word q) : mark (b (observe w) ≠ predict i (A w)) ≤
        mark (readX val (A w) ≠ g (A w)) + ∑ s, mismatch b val (w,s) := by
      by_cases hh : readX val (A w) = g (A w)
      · rw [hi,← hh]
        apply le_trans _ ((one_term (fun s => mismatch b val (w,s)) (.inl 6)).trans
          (Nat.le_add_left _ _))
        exact le_rfl
      · rw [mark_of hh]; exact (mark_le _).trans (Nat.le_add_right _ _)
    apply (sum_le_sum (s := univ) fun w _ => one w).trans
    rw [sum_add_distrib]
    rw [Fintype.sum_prod_type (mismatch b val)] at hv
    omega
  · refine ⟨none,?_⟩
    rw [mark_sum]
    apply (card_le_univ _).trans
    rw [word_card]
    omega

end KahnDisproof.Pure
