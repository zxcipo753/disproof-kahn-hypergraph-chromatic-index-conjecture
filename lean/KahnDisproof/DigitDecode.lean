module

public import KahnDisproof.DigitSchedule

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Digit
open Tests Petersen Ports

variable {q d m : ℕ}

def output (S : Mask m) (w : Word m) := parity S (A w) && parity S (B w)

theorem balanced (S : Mask m) (hs : 1 < S.card) :
    4 * (∑ w, mark (output S w = true)) = 4 ^ m := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have ht (T : Mask m) :
      mark (parity S T = true) + mark (parity S (toggle i T) = true) = 1 := by
    have hp : parity S {i} = true := by simp [parity,psi_single,hi]
    change _ + mark (parity S (symmDiff T {i}) = true) = _
    rw [parity_add,hp]
    cases parity S T <;> simp
  have hh := sum_congr (rfl : (univ : Finset (Mask m)) = univ) fun T _ => ht T
  rw [sum_add_distrib,Equiv.sum_comp (toggle i) (fun T => mark (parity S T = true)),
    sum_const,smul_eq_mul,card_univ,mask_card,mul_one,← two_mul] at hh
  unfold output
  rw [word_sum (fun u v => mark ((parity S u && parity S v) = true))]
  simp only [Bool.and_eq_true,mark_and,← mul_sum,← sum_mul]
  rw [show (4 : ℕ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num,← hh]
  ring

def read (z : Var d m → Bool) (j : Fin d) (u : Mask m) := z (.inl (j,u))

def loss (z : Var d m → Bool) (S : Fin d → Mask m) (W : Words d m) :=
  ∑ j, (productErr (read z j) (S j) (W j) + failed z (W,j,true))

theorem test_cost (z : Var d m → Bool) :
    (∑ t, failed z t) = ∑ j : Fin d, ∑ W : Words d m,
      (bad (read z j) (W j) + failed z (W,j,true)) := by
  rw [Fintype.sum_prod_type, sum_comm]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun W _ => ?_
  rw [Fintype.sum_bool]
  exact add_comm _ _

theorem tests (z : Var d m → Bool) : ∃ S : Fin d → Mask m,
    (∑ W, loss z S W) ≤ 3 * ∑ t, failed z t ∧
    (∀ j, 1 < (S j).card → count d m ≤ 24 * ∑ t, failed z t) := by
  choose S _hs hp using fun j => product_bound (read z j)
  have hpos : 0 < (4 : ℕ) ^ m := by positivity
  have hb (j : Fin d) :
      (∑ W : Words d m, productErr (read z j) (S j) (W j)) ≤
        3 * ∑ W : Words d m, bad (read z j) (W j) := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [marginal_word j (productErr _ _),mul_left_comm _ 3,marginal_word j (bad _),
      mul_left_comm 3]
    exact Nat.mul_le_mul_left _ (hp j)
  refine ⟨S,?_,?_⟩
  · rw [test_cost,mul_sum]
    unfold loss
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    rw [sum_add_distrib,sum_add_distrib]
    have := hb j
    omega
  · intro j hj
    have he : 4 ^ m ≤ 8 * (∑ w, productErr (read z j) (S j) w) := by
      by_contra! h
      exact hj.not_ge (at_most_one _ _ h)
    have ht := Nat.mul_le_mul_left (count d m) he
    rw [mul_left_comm _ 8,← marginal_word j (productErr _ _),mul_left_comm 8,mul_comm (count d m)
      (4 ^ m)] at ht
    have hu := Nat.le_of_mul_le_mul_left ht hpos
    rw [test_cost]
    have hk := one_term (fun k => ∑ W : Words d m,
      (bad (read z k) (W k) + failed z (W,k,true))) j
    rw [sum_add_distrib] at hk
    have := hb j
    omega

variable [NeZero d]

theorem decode_word (z : Var d m → Bool) (S : Fin d → Mask m) (W : Words d m)
    (he : loss z S W = 0) (hz : z (out W (lastDigit d)) = true) :
    ∀ j, output (S j) (W j) = true := by
  have hb (j : Fin d) := zeros (sum_zero_at he j)
  let f := fun j => read z j (C (W j))
  let g := fun j => z (out W j)
  have h (j) : g j = ((if j.val = 0 then f j else g (prior j)) && f j) := by
    have hh : identities (fun k => z (table (W,j,true) k)) := by
      by_contra hn
      exact Nat.zero_ne_one ((hb j).2.symm.trans (mark_of hn))
    have gate : g j = (z (input W j) && f j) := hh.2
    rw [gate,input]
    split <;> rfl
  have hf := (final_bit f).mp ((scan_unique f g h (lastDigit d)).symm.trans hz)
  intro j
  have ht : f j = output (S j) (W j) := by
    by_contra hn
    exact Nat.zero_ne_one ((hb j).1.symm.trans (mark_of hn))
  exact ht.symm.trans (hf j)

variable {a : Addr q d m} {f : Atom a → ℕ}

def bits (f : Atom a → ℕ) (n : N d m) := f (.inl n)

theorem decode (hf : feasible a f) :
    ∃ z : Var d m → Bool, (∑ p, mismatch (bits f) z p) ≤ 9 * holes a f ∧
      (∑ t, failed z t) ≤ 9 * holes a f := by
  have hl (l : L d m) :
      bits f (left l) + bits f (right (wire name) l) ≤ 1 := by
    rw [bits,bits,← link_load]; exact hf _
  have hm : (∑ l, gap name (bits f) l) +
      (∑ t, ∑ r, (1 - ∑ n ∈ row t r, bits f n)) ≤ holes a f := by
    have h₁ (l : L d m) : hole a f (.inl l) = gap name (bits f) l := by
      exact congrArg (fun k : ℕ => 1 - k) (link_load a f l)
    have h₂ (t : Test d m) (r : Fin 5) :
        hole a f (.inr (.inl (t,r))) = 1 - ∑ n ∈ row t r, bits f n := by
      change 1 - load a f (eqPt a (t,r)) = _
      rw [eq_load]
      rfl
    rw [holes,Fintype.sum_sum_type (hole a f),
      Fintype.sum_sum_type (fun t : Eqn d m ⊕ End d m => hole a f (.inr t)),
      Fintype.sum_prod_type (fun e : Eqn d m => hole a f (.inr (.inl e)))]
    simp only [h₁,h₂]
    rw [← add_assoc]
    exact (le_of_eq (by convert rfl)).trans (Nat.le_add_right _ _)
  obtain ⟨z,hz⟩ := sharp_decode name (bits f) hl polarity
  change (∑ p, mismatch (bits f) z p) ≤ _ at hz
  refine ⟨z,by omega,?_⟩
  have one (t : Test d m) : failed z t ≤
      (∑ r, (1 - ∑ n ∈ row t r, bits f n)) + ∑ j, mismatch (bits f) z (.inl (t,j)) := by
    by_cases he : (∑ r, (1 - ∑ n ∈ row t r, bits f n)) +
        (∑ j, mismatch (bits f) z (.inl (t,j))) = 0
    · have ht (r) : ∑ n ∈ row t r, bits f n = 1 := by
        have hh : (∑ n ∈ row t r, bits f n) ≤ 1 := by
          have hw := hf (eqPt a (t,r))
          rw [eq_load] at hw
          exact hw
        have := sum_zero_at (zeros he).1 r
        omega
      rw [pass t _ _ ht (sum_zero_at (zeros he).2)]; exact Nat.zero_le _
    · exact (mark_le _).trans (by omega)
  apply (sum_le_sum (s := univ) fun t _ => one t).trans
  rw [sum_add_distrib]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at hz
  omega

def charge (f : Atom a → ℕ) (z : Var d m → Bool) (S : Fin d → Mask m) (x : End d m) :=
  loss z S x.1 + mismatch (bits f) z (.inr x)

theorem advice (hf : feasible a f) : ∃ (c : End d m → ℕ) (S : Fin d → Mask m),
    (∑ x, c x) ≤ 279 * holes a f ∧
    (∀ j, 1 < (S j).card → count d m ≤ 216 * holes a f) ∧
    ∀ l, f (.inr l) ≠ 0 → ∀ x, hits a x l → c x = 0 →
      ∀ j, output (S j) (x.1 j) = true := by
  obtain ⟨z,h₁,h₂⟩ := decode hf
  obtain ⟨S,h₃,h₄⟩ := tests z
  refine ⟨charge f z S,S,?_,fun j hj => (h₄ j hj).trans (by omega),?_⟩
  · unfold charge
    rw [sum_add_distrib,Fintype.sum_prod_type (fun x : End d m => loss z S x.1)]
    simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← mul_sum]
    rw [Fintype.sum_sum_type] at h₁
    omega
  · intro l hl x hx hc
    obtain ⟨he,hm⟩ := zeros hc
    apply decode_word _ _ _ he
    have hv := hf (ep a x)
    rw [ep_load] at hv
    have hw := one_term (fun t => mark (hits a x t) * f (.inr t)) l
    rw [mark_of hx,one_mul] at hw
    have hh : f (.inl (readNode (.inr x))) = 0 := by omega
    change mark (f (.inl (readNode (.inr x))) ≠ mark ((!z (out x.1 (lastDigit d))) = true)) = 0 at hm
    cases h : z (out x.1 (lastDigit d)) <;> simp [hh,h] at hm ⊢

end KahnDisproof.Digit
