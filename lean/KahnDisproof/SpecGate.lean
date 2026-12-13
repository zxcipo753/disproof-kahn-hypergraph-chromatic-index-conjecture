module

public import Mathlib

@[expose] public section

/-!
The edge type labels individual jobs. Only the support map forgets the labels.
All witnesses in the four statements are finite and live in the first universe.
For the asymptotic assertion the quantifiers range over all such witnesses.
-/

namespace KahnDisproof

/-- The edge type labels copies, so the support map can have nontrivial fibers. -/
structure MultiHypergraph (V E : Type*) [DecidableEq V] where
  support : E → Finset V

def IsUniform {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E) (k : ℕ) : Prop :=
  ∀ e : E, (H.support e).card = k

def degOn {V E : Type*} [DecidableEq V] [Fintype E]
    (H : MultiHypergraph V E) (S : Finset V) : ℕ :=
  (Finset.univ.filter (fun e : E => S ⊆ H.support e)).card

def vertexDeg {V E : Type*} [DecidableEq V] [Fintype E]
    (H : MultiHypergraph V E) (v : V) : ℕ :=
  degOn H {v}

def HasMaxDegree {V E : Type*} [DecidableEq V] [Fintype E]
    (H : MultiHypergraph V E) (D : ℕ) : Prop :=
  (∀ v : V, vertexDeg H v ≤ D) ∧ ∃ v : V, vertexDeg H v = D

def HasCodegree {V E : Type*} [DecidableEq V] [Fintype E]
    (H : MultiHypergraph V E) (j C : ℕ) : Prop :=
  (∀ S : Finset V, S.card = j → degOn H S ≤ C) ∧
    ∃ S : Finset V, S.card = j ∧ degOn H S = C

def IsMatching {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) (M : Finset E) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint (H.support e₁) (H.support e₂)

def HasProperEdgeColoring {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) (a : ℕ) : Prop :=
  ∃ c : E → Fin a, ∀ e₁ e₂ : E, e₁ ≠ e₂ → c e₁ = c e₂ → Disjoint (H.support e₁) (H.support e₂)

def HasListEdgeColoring {V E : Type*} [DecidableEq V]
    (H : MultiHypergraph V E) (a : ℕ) : Prop :=
  ∀ L : E → Finset ℕ, (∀ e : E, (L e).card = a) →
    ∃ c : E → ℕ, (∀ e : E, c e ∈ L e) ∧
      ∀ e₁ e₂ : E, e₁ ≠ e₂ → c e₁ = c e₂ → Disjoint (H.support e₁) (H.support e₂)

def HasFractionalEdgeColoring {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) (F : ℝ) : Prop :=
  ∃ (I : Finset (Finset E)) (w : Finset E → ℝ),
    (∀ M ∈ I, IsMatching H M ∧ 0 ≤ w M) ∧
    (∀ e : E, ∑ M ∈ I.filter (fun M => e ∈ M), w M = 1) ∧
    ∑ M ∈ I, w M ≤ F

def HasExactFractionalChromaticIndex {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) (F : ℝ) : Prop :=
  HasFractionalEdgeColoring H F ∧ ∀ F' : ℝ, HasFractionalEdgeColoring H F' → F ≤ F'

def IsSimple {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E) : Prop :=
  Function.Injective H.support

def IsLinear {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E) : Prop :=
  ∀ e₁ e₂ : E, e₁ ≠ e₂ → (H.support e₁ ∩ H.support e₂).card ≤ 1

def supportMultiplicity {V E : Type*} [DecidableEq V] [Fintype E]
    (H : MultiHypergraph V E) (e : E) : ℕ :=
  (Finset.univ.filter (fun e' : E => H.support e' = H.support e)).card

def restrict {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E) (P : E → Prop) :
    MultiHypergraph V {e // P e} :=
  ⟨fun e => H.support e.val⟩

namespace SpecGate

def kahn_disproof_triples : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    let D := 3 * q
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (H : MultiHypergraph V E),
    IsUniform H 3 ∧ HasMaxDegree H D ∧
    HasCodegree H 2 D ∧ HasCodegree H 3 D ∧
    HasExactFractionalChromaticIndex H (D : ℝ) ∧
    (∀ a : ℕ, HasProperEdgeColoring H a → 247737604 * D ≤ 247737603 * a) ∧
    (∀ a : ℕ, HasListEdgeColoring H a → 247737604 * D ≤ 247737603 * a)

def kahn_disproof_all_uniformities : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ q : ℕ, 2 ≤ q →
    let D := 3 * q
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (H : MultiHypergraph V E),
    IsUniform H k ∧ HasMaxDegree H D ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ k → HasCodegree H j D) ∧
    HasExactFractionalChromaticIndex H (D : ℝ) ∧
    (∀ a : ℕ, HasProperEdgeColoring H a → 247737604 * D ≤ 247737603 * a) ∧
    (∀ a : ℕ, HasListEdgeColoring H a → 247737604 * D ≤ 247737603 * a)

def kahn_conjecture_false : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ¬ (∀ ε : ℝ, 0 < ε → ∃ F₀ : ℝ,
      ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (H : MultiHypergraph V E) (F : ℝ), IsUniform H k →
        HasExactFractionalChromaticIndex H F → F₀ ≤ F →
        ∃ a : ℕ, HasProperEdgeColoring H a ∧ (a : ℝ) ≤ (1 + ε) * F) ∧
    ¬ (∀ ε : ℝ, 0 < ε → ∃ F₀ : ℝ,
      ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (H : MultiHypergraph V E) (F : ℝ), IsUniform H k →
        HasExactFractionalChromaticIndex H F → F₀ ≤ F →
        ∃ a : ℕ, HasListEdgeColoring H a ∧ (a : ℝ) ≤ (1 + ε) * F)

def kahn_heavy_light_split : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    let D := 3 * q
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (H : MultiHypergraph V E),
    IsUniform H 3 ∧ HasMaxDegree H D ∧
    HasCodegree H 2 D ∧ HasCodegree H 3 D ∧
    HasExactFractionalChromaticIndex H (D : ℝ) ∧
    (∀ e : E, supportMultiplicity H e = 1 ∨ D ≤ 8 * supportMultiplicity H e) ∧
    (∀ a : ℕ, HasProperEdgeColoring H a → 247737604 * D ≤ 247737603 * (a + 97)) ∧
    (∀ a : ℕ, HasListEdgeColoring H a → 247737604 * D ≤ 247737603 * (a + 97)) ∧
    (8 < D →
      let Heavy := {e : E // D ≤ 8 * supportMultiplicity H e}
      let Light := {e : E // supportMultiplicity H e = 1}
      let G : MultiHypergraph V Heavy := restrict H (fun e => D ≤ 8 * supportMultiplicity H e)
      let J : MultiHypergraph V Light := restrict H (fun e => supportMultiplicity H e = 1)
      HasExactFractionalChromaticIndex G (D : ℝ) ∧
      HasProperEdgeColoring G D ∧
      (∀ v : V, ((Finset.univ.image G.support).filter (fun S => v ∈ S)).card ≤ 4) ∧
      IsSimple J ∧ IsLinear J ∧
      HasExactFractionalChromaticIndex J (D : ℝ) ∧
      HasListEdgeColoring J (D + 2))

end SpecGate
end KahnDisproof
