module

public import KahnDisproof.Main

@[expose] public section

/-!
Each equality expands the specification down to finite sets,
cardinalities, disjointness, functions and real sums. The final queries cover every result,
its specification equality and the conjunction of all results.
-/

namespace KahnDisproof.Audit

theorem spec_gate_kahn_disproof_triples :
    SpecGate.kahn_disproof_triples =
    (∀ q : ℕ, 2 ≤ q →
    let D := 3 * q
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (H : MultiHypergraph V E),
    (∀ e : E, (H.support e).card = 3) ∧ ((∀ v : V, (Finset.univ.filter (fun e : E => {v} ⊆ H.support e)).card ≤ D) ∧
      ∃ v : V, (Finset.univ.filter (fun e : E => {v} ⊆ H.support e)).card = D) ∧
    ((∀ S : Finset V, S.card = 2 → (Finset.univ.filter (fun e : E => S ⊆ H.support e)).card ≤ D) ∧
      ∃ S : Finset V, S.card = 2 ∧ (Finset.univ.filter (fun e : E => S ⊆ H.support e)).card = D) ∧ ((∀ S : Finset V, S.card = 3 → (Finset.univ.filter (fun e : E => S ⊆ H.support e)).card ≤ D) ∧
      ∃ S : Finset V, S.card = 3 ∧ (Finset.univ.filter (fun e : E => S ⊆ H.support e)).card = D) ∧
    ((∃ (I : Finset (Finset E)) (w : Finset E → ℝ),
        (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
          Disjoint (H.support e₁) (H.support e₂)) ∧ 0 ≤ w M) ∧
        (∀ e : E, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
        ∑ M ∈ I, w M ≤ (D : ℝ)) ∧
      ∀ F' : ℝ, (∃ (I : Finset (Finset E)) (w : Finset E → ℝ),
        (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
          Disjoint (H.support e₁) (H.support e₂)) ∧ 0 ≤ w M) ∧
        (∀ e : E, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
        ∑ M ∈ I, w M ≤ F') → (D : ℝ) ≤ F') ∧
    (∀ a : ℕ, (∃ c : E → Fin a,
        ∀ e₁ e₂ : E, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (H.support e₁) (H.support e₂)) → 247737604 * D ≤ 247737603 * a) ∧
    (∀ a : ℕ, (∀ L : E → Finset ℕ, (∀ e : E, (L e).card = a) →
        ∃ c : E → ℕ, (∀ e : E, c e ∈ L e) ∧
        ∀ e₁ e₂ : E, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (H.support e₁) (H.support e₂)) → 247737604 * D ≤ 247737603 * a)) :=
  rfl

theorem spec_gate_kahn_disproof_all_uniformities :
    SpecGate.kahn_disproof_all_uniformities =
    (∀ k : ℕ, 3 ≤ k → ∀ q : ℕ, 2 ≤ q →
    let D := 3 * q
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (H : MultiHypergraph V E),
    (∀ e : E, (H.support e).card = k) ∧ ((∀ v : V, (Finset.univ.filter (fun e : E => {v} ⊆ H.support e)).card ≤ D) ∧
      ∃ v : V, (Finset.univ.filter (fun e : E => {v} ⊆ H.support e)).card = D) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ k → ((∀ S : Finset V, S.card = j → (Finset.univ.filter (fun e : E => S ⊆ H.support e)).card ≤ D) ∧
      ∃ S : Finset V, S.card = j ∧ (Finset.univ.filter (fun e : E => S ⊆ H.support e)).card = D)) ∧
    ((∃ (I : Finset (Finset E)) (w : Finset E → ℝ),
        (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
          Disjoint (H.support e₁) (H.support e₂)) ∧ 0 ≤ w M) ∧
        (∀ e : E, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
        ∑ M ∈ I, w M ≤ (D : ℝ)) ∧
      ∀ F' : ℝ, (∃ (I : Finset (Finset E)) (w : Finset E → ℝ),
        (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
          Disjoint (H.support e₁) (H.support e₂)) ∧ 0 ≤ w M) ∧
        (∀ e : E, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
        ∑ M ∈ I, w M ≤ F') → (D : ℝ) ≤ F') ∧
    (∀ a : ℕ, (∃ c : E → Fin a,
        ∀ e₁ e₂ : E, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (H.support e₁) (H.support e₂)) → 247737604 * D ≤ 247737603 * a) ∧
    (∀ a : ℕ, (∀ L : E → Finset ℕ, (∀ e : E, (L e).card = a) →
        ∃ c : E → ℕ, (∀ e : E, c e ∈ L e) ∧
        ∀ e₁ e₂ : E, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (H.support e₁) (H.support e₂)) → 247737604 * D ≤ 247737603 * a)) :=
  rfl

theorem spec_gate_kahn_conjecture_false :
    SpecGate.kahn_conjecture_false =
    (∀ k : ℕ, 3 ≤ k →
    ¬ (∀ ε : ℝ, 0 < ε → ∃ F₀ : ℝ,
      ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (H : MultiHypergraph V E) (F : ℝ), (∀ e : E, (H.support e).card = k) →
        ((∃ (I : Finset (Finset E)) (w : Finset E → ℝ),
        (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
          Disjoint (H.support e₁) (H.support e₂)) ∧ 0 ≤ w M) ∧
        (∀ e : E, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
        ∑ M ∈ I, w M ≤ F) ∧
      ∀ F' : ℝ, (∃ (I : Finset (Finset E)) (w : Finset E → ℝ),
        (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
          Disjoint (H.support e₁) (H.support e₂)) ∧ 0 ≤ w M) ∧
        (∀ e : E, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
        ∑ M ∈ I, w M ≤ F') → F ≤ F') → F₀ ≤ F →
        ∃ a : ℕ, (∃ c : E → Fin a,
        ∀ e₁ e₂ : E, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (H.support e₁) (H.support e₂)) ∧ (a : ℝ) ≤ (1 + ε) * F) ∧
    ¬ (∀ ε : ℝ, 0 < ε → ∃ F₀ : ℝ,
      ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (H : MultiHypergraph V E) (F : ℝ), (∀ e : E, (H.support e).card = k) →
        ((∃ (I : Finset (Finset E)) (w : Finset E → ℝ),
        (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
          Disjoint (H.support e₁) (H.support e₂)) ∧ 0 ≤ w M) ∧
        (∀ e : E, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
        ∑ M ∈ I, w M ≤ F) ∧
      ∀ F' : ℝ, (∃ (I : Finset (Finset E)) (w : Finset E → ℝ),
        (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
          Disjoint (H.support e₁) (H.support e₂)) ∧ 0 ≤ w M) ∧
        (∀ e : E, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
        ∑ M ∈ I, w M ≤ F') → F ≤ F') → F₀ ≤ F →
        ∃ a : ℕ, (∀ L : E → Finset ℕ, (∀ e : E, (L e).card = a) →
        ∃ c : E → ℕ, (∀ e : E, c e ∈ L e) ∧
        ∀ e₁ e₂ : E, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (H.support e₁) (H.support e₂)) ∧ (a : ℝ) ≤ (1 + ε) * F)) :=
  rfl

theorem spec_gate_kahn_heavy_light_split :
    SpecGate.kahn_heavy_light_split =
    (∀ q : ℕ, 2 ≤ q →
    let D := 3 * q
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (H : MultiHypergraph V E),
    (∀ e : E, (H.support e).card = 3) ∧ ((∀ v : V, (Finset.univ.filter (fun e : E => {v} ⊆ H.support e)).card ≤ D) ∧
      ∃ v : V, (Finset.univ.filter (fun e : E => {v} ⊆ H.support e)).card = D) ∧
    ((∀ S : Finset V, S.card = 2 → (Finset.univ.filter (fun e : E => S ⊆ H.support e)).card ≤ D) ∧
      ∃ S : Finset V, S.card = 2 ∧ (Finset.univ.filter (fun e : E => S ⊆ H.support e)).card = D) ∧ ((∀ S : Finset V, S.card = 3 → (Finset.univ.filter (fun e : E => S ⊆ H.support e)).card ≤ D) ∧
      ∃ S : Finset V, S.card = 3 ∧ (Finset.univ.filter (fun e : E => S ⊆ H.support e)).card = D) ∧
    ((∃ (I : Finset (Finset E)) (w : Finset E → ℝ),
        (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
          Disjoint (H.support e₁) (H.support e₂)) ∧ 0 ≤ w M) ∧
        (∀ e : E, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
        ∑ M ∈ I, w M ≤ (D : ℝ)) ∧
      ∀ F' : ℝ, (∃ (I : Finset (Finset E)) (w : Finset E → ℝ),
        (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
          Disjoint (H.support e₁) (H.support e₂)) ∧ 0 ≤ w M) ∧
        (∀ e : E, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
        ∑ M ∈ I, w M ≤ F') → (D : ℝ) ≤ F') ∧
    (∀ e : E, (Finset.univ.filter (fun e' : E => H.support e' = H.support e)).card = 1 ∨ D ≤ 8 * (Finset.univ.filter (fun e' : E => H.support e' = H.support e)).card) ∧
    (∀ a : ℕ, (∃ c : E → Fin a,
        ∀ e₁ e₂ : E, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (H.support e₁) (H.support e₂)) → 247737604 * D ≤ 247737603 * (a + 97)) ∧
    (∀ a : ℕ, (∀ L : E → Finset ℕ, (∀ e : E, (L e).card = a) →
        ∃ c : E → ℕ, (∀ e : E, c e ∈ L e) ∧
        ∀ e₁ e₂ : E, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (H.support e₁) (H.support e₂)) → 247737604 * D ≤ 247737603 * (a + 97)) ∧
    (8 < D →
      let Heavy := {e : E // D ≤ 8 * (Finset.univ.filter (fun e' : E => H.support e' = H.support e)).card}
      let Light := {e : E // (Finset.univ.filter (fun e' : E => H.support e' = H.support e)).card = 1}
      let G : MultiHypergraph V Heavy := ⟨fun e => H.support e.val⟩
      let J : MultiHypergraph V Light := ⟨fun e => H.support e.val⟩
      ((∃ (I : Finset (Finset Heavy)) (w : Finset Heavy → ℝ),
        (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
          Disjoint (G.support e₁) (G.support e₂)) ∧ 0 ≤ w M) ∧
        (∀ e : Heavy, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
        ∑ M ∈ I, w M ≤ (D : ℝ)) ∧
      ∀ F' : ℝ, (∃ (I : Finset (Finset Heavy)) (w : Finset Heavy → ℝ),
        (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
          Disjoint (G.support e₁) (G.support e₂)) ∧ 0 ≤ w M) ∧
        (∀ e : Heavy, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
        ∑ M ∈ I, w M ≤ F') → (D : ℝ) ≤ F') ∧
      (∃ c : Heavy → Fin D,
        ∀ e₁ e₂ : Heavy, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (G.support e₁) (G.support e₂)) ∧
      (∀ v : V, ((Finset.univ.image G.support).filter (fun S => v ∈ S)).card ≤ 4) ∧
      (∀ ⦃x y : Light⦄, J.support x = J.support y → x = y) ∧
      (∀ x y : Light, x ≠ y → (J.support x ∩ J.support y).card ≤ 1) ∧
      ((∃ (I : Finset (Finset Light)) (w : Finset Light → ℝ),
        (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
          Disjoint (J.support e₁) (J.support e₂)) ∧ 0 ≤ w M) ∧
        (∀ e : Light, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
        ∑ M ∈ I, w M ≤ (D : ℝ)) ∧
      ∀ F' : ℝ, (∃ (I : Finset (Finset Light)) (w : Finset Light → ℝ),
        (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
          Disjoint (J.support e₁) (J.support e₂)) ∧ 0 ≤ w M) ∧
        (∀ e : Light, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
        ∑ M ∈ I, w M ≤ F') → (D : ℝ) ≤ F') ∧
      (∀ L : Light → Finset ℕ, (∀ e : Light, (L e).card = (D + 2)) →
        ∃ c : Light → ℕ, (∀ e : Light, c e ∈ L e) ∧
        ∀ e₁ e₂ : Light, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (J.support e₁) (J.support e₂)))) :=
  rfl

theorem spec_gate_kahn_list_sampling_upper_bound :
    SpecGate.kahn_list_sampling_upper_bound =
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    (m : V → ℕ) (m₀ : ℕ), 0 < m₀ → (∀ v, m₀ ≤ m v) →
    ∀ (I : Type) [Fintype I] (S : I → Finset (Σ v, Fin (m v))) (w : I → ℝ),
      (∀ i, 0 ≤ w i) →
      (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → x.1 ≠ y.1 ∧ ¬ G.Adj x.1 y.1) →
      (∀ x, (∑ i ∈ Finset.univ.filter (fun i => x ∈ S i), w i) = 1) →
      ∀ F : ℝ, (∑ i, w i) ≤ F → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ L₀ L : (Σ v, Fin (m v)) → Finset ℕ,
        (∀ x, L x ⊆ L₀ x ∧ (L x).card = ⌈(1 + η) * F⌉₊) →
        let J := (Finset.univ.image (fun x => (x.1, L x))).card
        (J : ℝ) * Real.exp (-(η ^ 2) * m₀ / 4) < 1 →
        ∃ c : (Σ v, Fin (m v)) → ℕ, (∀ x, c x ∈ L x ∧ c x ∈ L₀ x) ∧
          ∀ x y, x ≠ y → x.1 = y.1 ∨ G.Adj x.1 y.1 → c x ≠ c y) :=
  rfl

theorem spec_gate_kahn_pure_large_multiplicities :
    SpecGate.kahn_pure_large_multiplicities =
    (∀ D : ℕ, 1 ≤ D →
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (H : MultiHypergraph V E),
      (∀ e : E, (H.support e).card = 3) ∧ ((∀ v : V, (Finset.univ.filter (fun e : E => {v} ⊆ H.support e)).card ≤ D) ∧
        ∃ v : V, (Finset.univ.filter (fun e : E => {v} ⊆ H.support e)).card = D) ∧ ((∃ (I : Finset (Finset E)) (w : Finset E → ℝ),
          (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
            Disjoint (H.support e₁) (H.support e₂)) ∧ 0 ≤ w M) ∧
          (∀ e : E, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
          ∑ M ∈ I, w M ≤ (D : ℝ)) ∧
        ∀ F' : ℝ, (∃ (I : Finset (Finset E)) (w : Finset E → ℝ),
          (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
            Disjoint (H.support e₁) (H.support e₂)) ∧ 0 ≤ w M) ∧
          (∀ e : E, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
          ∑ M ∈ I, w M ≤ F') → (D : ℝ) ≤ F') ∧
      (∀ e, D ≤ 8 * (Finset.univ.filter (fun e' : E => H.support e' = H.support e)).card) ∧
      (∀ v, ((Finset.univ.image H.support).filter (fun S => v ∈ S)).card ≤ 4) ∧
      (∀ e, ((Finset.univ.image H.support).filter
        (fun S => S ≠ H.support e ∧ ¬ Disjoint S (H.support e))).card ≤ 9) ∧
      (∀ a : ℕ, (∃ c : E → Fin a, ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (H.support e₁) (H.support e₂)) →
        (D : ℝ) + Real.sqrt (D : ℝ) / 2283120 - 5 ≤ (a : ℝ)) ∧
      (∀ a : ℕ, (∀ L : E → Finset ℕ, (∀ e : E, (L e).card = a) →
          ∃ c : E → ℕ, (∀ e : E, c e ∈ L e) ∧ ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
            Disjoint (H.support e₁) (H.support e₂)) →
        (D : ℝ) + Real.sqrt (D : ℝ) / 2283120 - 5 ≤ (a : ℝ))) :=
  rfl

theorem spec_gate_kahn_transfer_lemma :
    SpecGate.kahn_transfer_lemma =
    (∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (H : MultiHypergraph V E) (D u s : ℕ), 1 ≤ D → 1 ≤ u → u ≤ D →
    (∀ e : E, (H.support e).card = 3) → ((∀ v : V, (Finset.univ.filter (fun e : E => {v} ⊆ H.support e)).card ≤ D) ∧
        ∃ v : V, (Finset.univ.filter (fun e : E => {v} ⊆ H.support e)).card = D) → (∃ M' : Fin (2 * D) → Finset E,
        (∀ i, ∀ e₁ ∈ M' i, ∀ e₂ ∈ M' i, e₁ ≠ e₂ →
          Disjoint (H.support e₁) (H.support e₂)) ∧
        ∀ e, (Finset.univ.filter (fun i => e ∈ M' i)).card = 2) →
    ∀ M : Finset (Finset V), M ⊆ Finset.univ.image H.support →
      (∀ v, (M.filter (fun S => v ∈ S)).card ≤ s) →
      (∃ part : V → Fin 3, ∀ e, H.support e ∉ M →
        ∀ j : Fin 3, ∃! v, v ∈ H.support e ∧ part v = j) →
      (∀ e f, H.support e ∉ M → H.support f ∉ M → e ≠ f →
        (H.support e ∩ H.support f).card ≤ 1) →
      let r := (D + u - 1) / u
      ∃ (W F : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype F) (_ : DecidableEq F)
        (J : MultiHypergraph W F),
        (∀ e : F, (J.support e).card = 3) ∧ ((∀ v : W, (Finset.univ.filter (fun e : F => {v} ⊆ J.support e)).card ≤ D) ∧
        ∃ v : W, (Finset.univ.filter (fun e : F => {v} ⊆ J.support e)).card = D) ∧ (∃ part : W → Fin 3, ∀ e, ∀ j : Fin 3, ∃! v, v ∈ J.support e ∧ part v = j) ∧ (∃ M' : Fin (2 * D) → Finset F,
        (∀ i, ∀ e₁ ∈ M' i, ∀ e₂ ∈ M' i, e₁ ≠ e₂ →
          Disjoint (J.support e₁) (J.support e₂)) ∧
        ∀ e, (Finset.univ.filter (fun i => e ∈ M' i)).card = 2) ∧
        (∀ e f, J.support e ≠ J.support f → (J.support e ∩ J.support f).card ≤ 1) ∧ (∀ e, (Finset.univ.filter (fun e' : F => J.support e' = J.support e)).card ≤ u) ∧
        ((∃ e, H.support e ∈ M ∧ (Finset.univ.filter (fun e' : E => H.support e' = H.support e)).card = D) →
          ((∀ S : Finset W, S.card = 2 → (Finset.univ.filter (fun e : F => S ⊆ J.support e)).card ≤ u) ∧
          ∃ S : Finset W, S.card = 2 ∧ (Finset.univ.filter (fun e : F => S ⊆ J.support e)).card = u) ∧ ((∀ S : Finset W, S.card = 3 → (Finset.univ.filter (fun e : F => S ⊆ J.support e)).card ≤ u) ∧
          ∃ S : Finset W, S.card = 3 ∧ (Finset.univ.filter (fun e : F => S ⊆ J.support e)).card = u)) ∧
        ∀ b : ℕ, 1 ≤ b → ∀ a : ℕ,
          ((∃ c : (E × Fin b) → Fin a, ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (H.support e₁.1) (H.support e₂.1)) →
            (∃ c : (F × Fin b) → Fin a, ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (J.support e₁.1) (J.support e₂.1))) ∧
          ((∃ c : (F × Fin b) → Fin a, ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (J.support e₁.1) (J.support e₂.1)) →
            (∃ c : (E × Fin b) → Fin (a + 9 * s * r * (a - b * D)), ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (H.support e₁.1) (H.support e₂.1)))) :=
  rfl

theorem spec_gate_kahn_prescribed_codegrees_replication :
    SpecGate.kahn_prescribed_codegrees_replication =
    (∀ D u : ℕ, 3 ≤ D → 1 ≤ u → u ≤ D →
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (R : MultiHypergraph V E), ((∀ e : E, (R.support e).card = 3) ∧ (∀ v, (Finset.univ.filter (fun e : E => {v} ⊆ R.support e)).card = D) ∧ (∃ part : V → Fin 3, ∀ e, ∀ j : Fin 3, ∃! v, v ∈ R.support e ∧ part v = j) ∧
  ((∀ S : Finset V, S.card = 2 → (Finset.univ.filter (fun e : E => S ⊆ R.support e)).card ≤ u) ∧
          ∃ S : Finset V, S.card = 2 ∧ (Finset.univ.filter (fun e : E => S ⊆ R.support e)).card = u) ∧ ((∀ S : Finset V, S.card = 3 → (Finset.univ.filter (fun e : E => S ⊆ R.support e)).card ≤ u) ∧
          ∃ S : Finset V, S.card = 3 ∧ (Finset.univ.filter (fun e : E => S ⊆ R.support e)).card = u) ∧ (∀ e f, R.support e ≠ R.support f → (R.support e ∩ R.support f).card ≤ 1) ∧ (∃ M : Fin (2 * D) → Finset E, (∀ i, (∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint (R.support e₁) (R.support e₂))) ∧
    (∀ i v, ∃ e ∈ M i, v ∈ R.support e) ∧
    ∀ e, (Finset.univ.filter (fun i => e ∈ M i)).card = 2) ∧
  ∀ b : ℕ, 1 ≤ b →
    ((∃ (I : Finset (Finset (E × Fin b))) (w : Finset (E × Fin b) → ℝ),
          (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
            Disjoint (R.support e₁.1) (R.support e₂.1)) ∧ 0 ≤ w M) ∧
          (∀ e : (E × Fin b), ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
          ∑ M ∈ I, w M ≤ (↑(b * D : ℕ) : ℝ)) ∧
        ∀ F' : ℝ, (∃ (I : Finset (Finset (E × Fin b))) (w : Finset (E × Fin b) → ℝ),
          (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
            Disjoint (R.support e₁.1) (R.support e₂.1)) ∧ 0 ≤ w M) ∧
          (∀ e : (E × Fin b), ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
          ∑ M ∈ I, w M ≤ F') → (↑(b * D : ℕ) : ℝ) ≤ F') ∧
    (Even b → (∃ c : (E × Fin b) → Fin (b * D), ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (R.support e₁.1) (R.support e₂.1))) ∧
    (Odd b → (∃ c : (E × Fin b) → Fin (b * D + D / 3), ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (R.support e₁.1) (R.support e₂.1)) ∧
      (∀ a, (∃ c : (E × Fin b) → Fin a, ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (R.support e₁.1) (R.support e₂.1)) → 400000000 * (b * D) + u ≤ 400000000 * a) ∧
      (∀ a, (∀ L : (E × Fin b) → Finset ℕ, (∀ e : (E × Fin b), (L e).card = a) →
          ∃ c : (E × Fin b) → ℕ, (∀ e : (E × Fin b), c e ∈ L e) ∧ ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
            Disjoint (R.support e₁.1) (R.support e₂.1)) → 400000000 * (b * D) + u ≤ 400000000 * a)))) :=
  rfl

theorem spec_gate_kahn_shorter_addresses_vertex_bound :
    SpecGate.kahn_shorter_addresses_vertex_bound =
    (∃ C_abs : ℕ, C_abs = 200000 ∧ ∀ d D u : ℕ, 1 ≤ d → 3 ≤ D → 1 ≤ u → u ≤ D →
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (R : MultiHypergraph V E),
      ((∀ e : E, (R.support e).card = 3) ∧ (∀ v, (Finset.univ.filter (fun e : E => {v} ⊆ R.support e)).card = D) ∧ (∃ part : V → Fin 3, ∀ e, ∀ j : Fin 3, ∃! v, v ∈ R.support e ∧ part v = j) ∧
  ((∀ S : Finset V, S.card = 2 → (Finset.univ.filter (fun e : E => S ⊆ R.support e)).card ≤ u) ∧
          ∃ S : Finset V, S.card = 2 ∧ (Finset.univ.filter (fun e : E => S ⊆ R.support e)).card = u) ∧ ((∀ S : Finset V, S.card = 3 → (Finset.univ.filter (fun e : E => S ⊆ R.support e)).card ≤ u) ∧
          ∃ S : Finset V, S.card = 3 ∧ (Finset.univ.filter (fun e : E => S ⊆ R.support e)).card = u) ∧ (∀ e f, R.support e ≠ R.support f → (R.support e ∩ R.support f).card ≤ 1) ∧ (∃ M : Fin (2 * D) → Finset E, (∀ i, (∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint (R.support e₁) (R.support e₂))) ∧
    (∀ i v, ∃ e ∈ M i, v ∈ R.support e) ∧
    ∀ e, (Finset.univ.filter (fun i => e ∈ M i)).card = 2) ∧
  ∀ b : ℕ, 1 ≤ b →
    ((∃ (I : Finset (Finset (E × Fin b))) (w : Finset (E × Fin b) → ℝ),
          (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
            Disjoint (R.support e₁.1) (R.support e₂.1)) ∧ 0 ≤ w M) ∧
          (∀ e : (E × Fin b), ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
          ∑ M ∈ I, w M ≤ (↑(b * D : ℕ) : ℝ)) ∧
        ∀ F' : ℝ, (∃ (I : Finset (Finset (E × Fin b))) (w : Finset (E × Fin b) → ℝ),
          (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
            Disjoint (R.support e₁.1) (R.support e₂.1)) ∧ 0 ≤ w M) ∧
          (∀ e : (E × Fin b), ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
          ∑ M ∈ I, w M ≤ F') → (↑(b * D : ℕ) : ℝ) ≤ F') ∧
    (Even b → (∃ c : (E × Fin b) → Fin (b * D), ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (R.support e₁.1) (R.support e₂.1))) ∧
    (Odd b → (∃ c : (E × Fin b) → Fin (b * D + D / 3), ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (R.support e₁.1) (R.support e₂.1)) ∧
      (∀ a, (∃ c : (E × Fin b) → Fin a, ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (R.support e₁.1) (R.support e₂.1)) → (400000000 * d * 4 ^ (d - 1)) * (b * D) + u ≤ (400000000 * d * 4 ^ (d - 1)) * a) ∧
      (∀ a, (∀ L : (E × Fin b) → Finset ℕ, (∀ e : (E × Fin b), (L e).card = a) →
          ∃ c : (E × Fin b) → ℕ, (∀ e : (E × Fin b), c e ∈ L e) ∧ ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
            Disjoint (R.support e₁.1) (R.support e₂.1)) → (400000000 * d * 4 ^ (d - 1)) * (b * D) + u ≤ (400000000 * d * 4 ^ (d - 1)) * a))) ∧
      Fintype.card V ≤ C_abs * d * D ^ 3 * 4 ^ (d * ⌈(D : ℝ) ^ ((1 : ℝ) / d)⌉₊)) :=
  rfl

theorem spec_gate_kahn_subexponential_linear_excess :
    SpecGate.kahn_subexponential_linear_excess =
    (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
    ∀ D : ℕ, 3 ≤ D → (∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
    (H : MultiHypergraph V E),
    (∀ e : E, (H.support e).card = 3) ∧ (∀ v, (Finset.univ.filter (fun e : E => {v} ⊆ H.support e)).card = D) ∧ (Fintype.card V : ℝ) ≤ (Real.exp (C * (D : ℝ) ^ ε)) ∧
    ((∃ (I : Finset (Finset E)) (w : Finset E → ℝ),
          (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
            Disjoint (H.support e₁) (H.support e₂)) ∧ 0 ≤ w M) ∧
          (∀ e : E, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
          ∑ M ∈ I, w M ≤ (D : ℝ)) ∧
        ∀ F' : ℝ, (∃ (I : Finset (Finset E)) (w : Finset E → ℝ),
          (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
            Disjoint (H.support e₁) (H.support e₂)) ∧ 0 ≤ w M) ∧
          (∀ e : E, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
          ∑ M ∈ I, w M ≤ F') → (D : ℝ) ≤ F') ∧
    ∀ a : ℕ, (∃ c : E → Fin a, ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (H.support e₁) (H.support e₂)) → (D : ℝ) + (c * D) ≤ (a : ℝ))) :=
  rfl

theorem spec_gate_kahn_polynomial_size_near_linear_excess :
    SpecGate.kahn_polynomial_size_near_linear_excess =
    (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ D : ℕ, 3 ≤ D →
    (∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
    (H : MultiHypergraph V E),
    (∀ e : E, (H.support e).card = 3) ∧ (∀ v, (Finset.univ.filter (fun e : E => {v} ⊆ H.support e)).card = D) ∧ (Fintype.card V : ℝ) ≤ (↑(K * D ^ K : ℕ)) ∧
    ((∃ (I : Finset (Finset E)) (w : Finset E → ℝ),
          (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
            Disjoint (H.support e₁) (H.support e₂)) ∧ 0 ≤ w M) ∧
          (∀ e : E, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
          ∑ M ∈ I, w M ≤ (D : ℝ)) ∧
        ∀ F' : ℝ, (∃ (I : Finset (Finset E)) (w : Finset E → ℝ),
          (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
            Disjoint (H.support e₁) (H.support e₂)) ∧ 0 ≤ w M) ∧
          (∀ e : E, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
          ∑ M ∈ I, w M ≤ F') → (D : ℝ) ≤ F') ∧
    ∀ a : ℕ, (∃ c : E → Fin a, ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (H.support e₁) (H.support e₂)) → (D : ℝ) + (c * (D : ℝ) ^ (1 - ε)) ≤ (a : ℝ))) :=
  rfl

theorem spec_gate_kahn_cubic_expander_list_excess :
    SpecGate.kahn_cubic_expander_list_excess =
    (∀ b : ℕ, 1 ≤ b → ∀ n : ℕ, n = Nat.choose (2*b) b ∨ n = 600*b →
    let X := Fin 2 × Fin (35*n)
    ∃ (G : SimpleGraph X) (_ : DecidableRel G.Adj)
      (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : MultiHypergraph W (X × Fin b)),
      (∀ v w, G.Adj v w → v.1 ≠ w.1) ∧
      (∀ v, (Finset.univ.filter (G.Adj v)).card = 3) ∧
      (∀ s : Fin 2, ∀ B : Finset (Fin (35*n)), 2*B.card ≤ 35*n →
        3781 * B.card ≤ 3780 * (Finset.univ.filter (fun y =>
          ∃ x ∈ B, G.Adj (s,x) (1-s,y))).card) ∧
      (∀ e : (X × Fin b), (H.support e).card = 3) ∧ ((∀ v : W, (Finset.univ.filter (fun e : (X × Fin b) => {v} ⊆ H.support e)).card ≤ 2*b) ∧
        ∃ v : W, (Finset.univ.filter (fun e : (X × Fin b) => {v} ⊆ H.support e)).card = 2*b) ∧ (∀ e, (Finset.univ.filter (fun e' : (X × Fin b) => H.support e' = H.support e)).card = b) ∧
      (∀ e g, e ≠ g → (¬ Disjoint (H.support e) (H.support g) ↔
        e.1 = g.1 ∨ G.Adj e.1 g.1)) ∧
      (∃ c : (X × Fin b) → Fin (2*b), ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (H.support e₁) (H.support e₂)) ∧
      (∀ a, (∃ c : (X × Fin b) → Fin a, ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
          Disjoint (H.support e₁) (H.support e₂)) → 2*b ≤ a) ∧
      ((∃ (I : Finset (Finset (X × Fin b))) (w : Finset (X × Fin b) → ℝ),
          (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
            Disjoint (H.support e₁) (H.support e₂)) ∧ 0 ≤ w M) ∧
          (∀ e : (X × Fin b), ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
          ∑ M ∈ I, w M ≤ (↑(2*b : ℕ) : ℝ)) ∧
        ∀ F' : ℝ, (∃ (I : Finset (Finset (X × Fin b))) (w : Finset (X × Fin b) → ℝ),
          (∀ M ∈ I, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
            Disjoint (H.support e₁) (H.support e₂)) ∧ 0 ≤ w M) ∧
          (∀ e : (X × Fin b), ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
          ∑ M ∈ I, w M ≤ F') → (↑(2*b : ℕ) : ℝ) ≤ F') ∧
      (∀ a, (∀ L : (X × Fin b) → Finset ℕ, (∀ e : (X × Fin b), (L e).card = a) →
          ∃ c : (X × Fin b) → ℕ, (∀ e : (X × Fin b), c e ∈ L e) ∧ ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
            Disjoint (H.support e₁) (H.support e₂)) → (∀ L : X → Finset ℕ, (∀ v, (L v).card = a) →
    ∃ C : X → Finset ℕ, (∀ v, C v ⊆ L v ∧ (C v).card = b) ∧
      ∀ v w, G.Adj v w → Disjoint (C v) (C w))) ∧
      (∀ a, (∀ L : X → Finset ℕ, (∀ v, (L v).card = a) →
    ∃ C : X → Finset ℕ, (∀ v, C v ⊆ L v ∧ (C v).card = b) ∧
      ∀ v w, G.Adj v w → Disjoint (C v) (C w)) → 2 * (b : ℝ) + Real.sqrt b / 36020 ≤ (a : ℝ)) ∧
      (∀ a, (∀ L : (X × Fin b) → Finset ℕ, (∀ e : (X × Fin b), (L e).card = a) →
          ∃ c : (X × Fin b) → ℕ, (∀ e : (X × Fin b), c e ∈ L e) ∧ ∀ e₁ e₂, e₁ ≠ e₂ → c e₁ = c e₂ →
            Disjoint (H.support e₁) (H.support e₂)) → 2 * (b : ℝ) + Real.sqrt b / 36020 ≤ (a : ℝ)) ∧
      (1600000000 ≤ b → (∃ L : X × Fin b → Finset ℕ,
    (∀ e, (L e).card = 2*b + ⌊Real.sqrt b / 40000⌋₊ - 1) ∧
    (∀ v, Function.Injective (fun i => L (v,i))) ∧
    (2 * (b : ℝ) + Real.sqrt b / 40000 - 1 ≤
      (↑(2*b + ⌊Real.sqrt b / 40000⌋₊ - 1 : ℕ) : ℝ) + 1) ∧
    ¬ ∃ f : X × Fin b → ℕ, (∀ e, f e ∈ L e) ∧
      ∀ e g, e ≠ g → f e = f g → Disjoint (H.support e) (H.support g)))) :=
  rfl

theorem verified_bundle :
    SpecGate.kahn_disproof_triples ∧
    SpecGate.kahn_disproof_all_uniformities ∧
    SpecGate.kahn_conjecture_false ∧
    SpecGate.kahn_heavy_light_split ∧
    SpecGate.kahn_list_sampling_upper_bound ∧
    SpecGate.kahn_pure_large_multiplicities ∧
    SpecGate.kahn_transfer_lemma ∧
    SpecGate.kahn_prescribed_codegrees_replication ∧
    SpecGate.kahn_shorter_addresses_vertex_bound ∧
    SpecGate.kahn_subexponential_linear_excess ∧
    SpecGate.kahn_polynomial_size_near_linear_excess ∧
    SpecGate.kahn_cubic_expander_list_excess :=
  ⟨KahnDisproof.kahn_disproof_triples,
   KahnDisproof.kahn_disproof_all_uniformities,
   KahnDisproof.kahn_conjecture_false,
   KahnDisproof.kahn_heavy_light_split,
   KahnDisproof.kahn_list_sampling_upper_bound,
   KahnDisproof.kahn_pure_large_multiplicities,
   KahnDisproof.kahn_transfer_lemma,
   KahnDisproof.kahn_prescribed_codegrees_replication,
   KahnDisproof.kahn_shorter_addresses_vertex_bound,
   KahnDisproof.kahn_subexponential_linear_excess,
   KahnDisproof.kahn_polynomial_size_near_linear_excess,
   KahnDisproof.kahn_cubic_expander_list_excess⟩

end KahnDisproof.Audit

#print axioms KahnDisproof.kahn_disproof_triples
#print axioms KahnDisproof.kahn_disproof_all_uniformities
#print axioms KahnDisproof.kahn_conjecture_false
#print axioms KahnDisproof.kahn_heavy_light_split
#print axioms KahnDisproof.kahn_list_sampling_upper_bound
#print axioms KahnDisproof.kahn_pure_large_multiplicities
#print axioms KahnDisproof.kahn_transfer_lemma
#print axioms KahnDisproof.kahn_prescribed_codegrees_replication
#print axioms KahnDisproof.kahn_shorter_addresses_vertex_bound
#print axioms KahnDisproof.kahn_subexponential_linear_excess
#print axioms KahnDisproof.kahn_polynomial_size_near_linear_excess
#print axioms KahnDisproof.kahn_cubic_expander_list_excess
#print axioms KahnDisproof.Audit.spec_gate_kahn_disproof_triples
#print axioms KahnDisproof.Audit.spec_gate_kahn_disproof_all_uniformities
#print axioms KahnDisproof.Audit.spec_gate_kahn_conjecture_false
#print axioms KahnDisproof.Audit.spec_gate_kahn_heavy_light_split
#print axioms KahnDisproof.Audit.spec_gate_kahn_list_sampling_upper_bound
#print axioms KahnDisproof.Audit.spec_gate_kahn_pure_large_multiplicities
#print axioms KahnDisproof.Audit.spec_gate_kahn_transfer_lemma
#print axioms KahnDisproof.Audit.spec_gate_kahn_prescribed_codegrees_replication
#print axioms KahnDisproof.Audit.spec_gate_kahn_shorter_addresses_vertex_bound
#print axioms KahnDisproof.Audit.spec_gate_kahn_subexponential_linear_excess
#print axioms KahnDisproof.Audit.spec_gate_kahn_polynomial_size_near_linear_excess
#print axioms KahnDisproof.Audit.spec_gate_kahn_cubic_expander_list_excess
#print axioms KahnDisproof.Audit.verified_bundle
