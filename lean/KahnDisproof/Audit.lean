module

public import KahnDisproof.Main

@[expose] public section

/-!
Each equality expands the specification down to finite sets,
cardinalities, disjointness, functions and real sums. The final nine
queries cover the four results, the four equalities and their bundle.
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

theorem verified_bundle :
    SpecGate.kahn_disproof_triples ∧
    SpecGate.kahn_disproof_all_uniformities ∧
    SpecGate.kahn_conjecture_false ∧
    SpecGate.kahn_heavy_light_split :=
  ⟨KahnDisproof.kahn_disproof_triples,
   KahnDisproof.kahn_disproof_all_uniformities,
   KahnDisproof.kahn_conjecture_false,
   KahnDisproof.kahn_heavy_light_split⟩

end KahnDisproof.Audit

#print axioms KahnDisproof.kahn_disproof_triples
#print axioms KahnDisproof.kahn_disproof_all_uniformities
#print axioms KahnDisproof.kahn_conjecture_false
#print axioms KahnDisproof.kahn_heavy_light_split
#print axioms KahnDisproof.Audit.spec_gate_kahn_disproof_triples
#print axioms KahnDisproof.Audit.spec_gate_kahn_disproof_all_uniformities
#print axioms KahnDisproof.Audit.spec_gate_kahn_conjecture_false
#print axioms KahnDisproof.Audit.spec_gate_kahn_heavy_light_split
#print axioms KahnDisproof.Audit.verified_bundle
