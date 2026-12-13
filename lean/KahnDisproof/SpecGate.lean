module

public import Mathlib

@[expose] public section

/-!
The edge type labels individual jobs. Only the support map forgets the labels.
All witnesses in these statements are finite and live in the first universe.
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

def replicateEdges {V E : Type} [DecidableEq V] (H : MultiHypergraph V E) (b : ℕ) :
    MultiHypergraph V (E × Fin b) := ⟨fun e => H.support e.1⟩

def Tripartite {V E : Type} [DecidableEq V] (H : MultiHypergraph V E) : Prop :=
  ∃ part : V → Fin 3, ∀ e, ∀ j : Fin 3, ∃! v, v ∈ H.support e ∧ part v = j

def LinearSupports {V E : Type} [DecidableEq V] (H : MultiHypergraph V E) : Prop :=
  ∀ e f, H.support e ≠ H.support f → (H.support e ∩ H.support f).card ≤ 1

def DoubleCover {V E : Type} [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (D : ℕ) : Prop :=
  ∃ M : Fin (2 * D) → Finset E, (∀ i, IsMatching H (M i)) ∧
    ∀ e, (Finset.univ.filter (fun i => e ∈ M i)).card = 2

def PerfectDoubleCover {V E : Type} [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (D : ℕ) : Prop :=
  ∃ M : Fin (2 * D) → Finset E, (∀ i, IsMatching H (M i)) ∧
    (∀ i v, ∃ e ∈ M i, v ∈ H.support e) ∧
    ∀ e, (Finset.univ.filter (fun i => e ∈ M i)).card = 2

def ReplicationConclusion {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (R : MultiHypergraph V E) (D u K : ℕ) : Prop :=
  IsUniform R 3 ∧ (∀ v, vertexDeg R v = D) ∧ Tripartite R ∧
  HasCodegree R 2 u ∧ HasCodegree R 3 u ∧ LinearSupports R ∧ PerfectDoubleCover R D ∧
  ∀ b : ℕ, 1 ≤ b →
    HasExactFractionalChromaticIndex (replicateEdges R b) (↑(b * D : ℕ)) ∧
    (Even b → HasProperEdgeColoring (replicateEdges R b) (b * D)) ∧
    (Odd b → HasProperEdgeColoring (replicateEdges R b) (b * D + D / 3) ∧
      (∀ a, HasProperEdgeColoring (replicateEdges R b) a → K * (b * D) + u ≤ K * a) ∧
      (∀ a, HasListEdgeColoring (replicateEdges R b) a → K * (b * D) + u ≤ K * a))

def RegularExample (D : ℕ) (size excess : ℝ) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
    (H : MultiHypergraph V E),
    IsUniform H 3 ∧ (∀ v, vertexDeg H v = D) ∧ (Fintype.card V : ℝ) ≤ size ∧
    HasExactFractionalChromaticIndex H (D : ℝ) ∧
    ∀ a : ℕ, HasProperEdgeColoring H a → (D : ℝ) + excess ≤ (a : ℝ)

def FoldList {X : Type} (G : SimpleGraph X) (b a : ℕ) : Prop :=
  ∀ L : X → Finset ℕ, (∀ v, (L v).card = a) →
    ∃ C : X → Finset ℕ, (∀ v, C v ⊆ L v ∧ (C v).card = b) ∧
      ∀ v w, G.Adj v w → Disjoint (C v) (C w)

def DistinctFailure {X W : Type} [DecidableEq W] {b : ℕ}
    (H : MultiHypergraph W (X × Fin b)) : Prop :=
  ∃ L : X × Fin b → Finset ℕ,
    (∀ e, (L e).card = 2*b + ⌊Real.sqrt b / 40000⌋₊ - 1) ∧
    (∀ v, Function.Injective (fun i => L (v,i))) ∧
    (2 * (b : ℝ) + Real.sqrt b / 40000 - 1 ≤
      (↑(2*b + ⌊Real.sqrt b / 40000⌋₊ - 1 : ℕ) : ℝ) + 1) ∧
    ¬ ∃ f : X × Fin b → ℕ, (∀ e, f e ∈ L e) ∧
      ∀ e g, e ≠ g → f e = f g → Disjoint (H.support e) (H.support g)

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

def kahn_list_sampling_upper_bound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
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
          ∀ x y, x ≠ y → x.1 = y.1 ∨ G.Adj x.1 y.1 → c x ≠ c y

def kahn_pure_large_multiplicities : Prop :=
  ∀ D : ℕ, 1 ≤ D →
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (H : MultiHypergraph V E),
      IsUniform H 3 ∧ HasMaxDegree H D ∧ HasExactFractionalChromaticIndex H (D : ℝ) ∧
      (∀ e, D ≤ 8 * supportMultiplicity H e) ∧
      (∀ v, ((Finset.univ.image H.support).filter (fun S => v ∈ S)).card ≤ 4) ∧
      (∀ e, ((Finset.univ.image H.support).filter
        (fun S => S ≠ H.support e ∧ ¬ Disjoint S (H.support e))).card ≤ 9) ∧
      (∀ a : ℕ, HasProperEdgeColoring H a →
        (D : ℝ) + Real.sqrt (D : ℝ) / 2283120 - 5 ≤ (a : ℝ)) ∧
      (∀ a : ℕ, HasListEdgeColoring H a →
        (D : ℝ) + Real.sqrt (D : ℝ) / 2283120 - 5 ≤ (a : ℝ))

def kahn_transfer_lemma : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (H : MultiHypergraph V E) (D u s : ℕ), 1 ≤ D → 1 ≤ u → u ≤ D →
    IsUniform H 3 → HasMaxDegree H D → DoubleCover H D →
    ∀ M : Finset (Finset V), M ⊆ Finset.univ.image H.support →
      (∀ v, (M.filter (fun S => v ∈ S)).card ≤ s) →
      (∃ part : V → Fin 3, ∀ e, H.support e ∉ M →
        ∀ j : Fin 3, ∃! v, v ∈ H.support e ∧ part v = j) →
      (∀ e f, H.support e ∉ M → H.support f ∉ M → e ≠ f →
        (H.support e ∩ H.support f).card ≤ 1) →
      let r := (D + u - 1) / u
      ∃ (W F : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype F) (_ : DecidableEq F)
        (J : MultiHypergraph W F),
        IsUniform J 3 ∧ HasMaxDegree J D ∧ Tripartite J ∧ DoubleCover J D ∧
        LinearSupports J ∧ (∀ e, supportMultiplicity J e ≤ u) ∧
        ((∃ e, H.support e ∈ M ∧ supportMultiplicity H e = D) →
          HasCodegree J 2 u ∧ HasCodegree J 3 u) ∧
        ∀ b : ℕ, 1 ≤ b → ∀ a : ℕ,
          (HasProperEdgeColoring (replicateEdges H b) a →
            HasProperEdgeColoring (replicateEdges J b) a) ∧
          (HasProperEdgeColoring (replicateEdges J b) a →
            HasProperEdgeColoring (replicateEdges H b) (a + 9 * s * r * (a - b * D)))

def kahn_prescribed_codegrees_replication : Prop :=
  ∀ D u : ℕ, 3 ≤ D → 1 ≤ u → u ≤ D →
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (R : MultiHypergraph V E), ReplicationConclusion R D u 400000000

def kahn_shorter_addresses_vertex_bound : Prop :=
  ∃ C_abs : ℕ, C_abs = 200000 ∧ ∀ d D u : ℕ, 1 ≤ d → 3 ≤ D → 1 ≤ u → u ≤ D →
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (R : MultiHypergraph V E),
      ReplicationConclusion R D u (400000000 * d * 4 ^ (d - 1)) ∧
      Fintype.card V ≤ C_abs * d * D ^ 3 * 4 ^ (d * ⌈(D : ℝ) ^ ((1 : ℝ) / d)⌉₊)

def kahn_subexponential_linear_excess : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
    ∀ D : ℕ, 3 ≤ D → RegularExample D (Real.exp (C * (D : ℝ) ^ ε)) (c * D)

def kahn_polynomial_size_near_linear_excess : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ D : ℕ, 3 ≤ D →
    RegularExample D (↑(K * D ^ K : ℕ)) (c * (D : ℝ) ^ (1 - ε))

def kahn_cubic_expander_list_excess : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∀ n : ℕ, n = Nat.choose (2*b) b ∨ n = 600*b →
    let X := Fin 2 × Fin (35*n)
    ∃ (G : SimpleGraph X) (_ : DecidableRel G.Adj)
      (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : MultiHypergraph W (X × Fin b)),
      (∀ v w, G.Adj v w → v.1 ≠ w.1) ∧
      (∀ v, (Finset.univ.filter (G.Adj v)).card = 3) ∧
      (∀ s : Fin 2, ∀ B : Finset (Fin (35*n)), 2*B.card ≤ 35*n →
        3781 * B.card ≤ 3780 * (Finset.univ.filter (fun y =>
          ∃ x ∈ B, G.Adj (s,x) (1-s,y))).card) ∧
      IsUniform H 3 ∧ HasMaxDegree H (2*b) ∧ (∀ e, supportMultiplicity H e = b) ∧
      (∀ e g, e ≠ g → (¬ Disjoint (H.support e) (H.support g) ↔
        e.1 = g.1 ∨ G.Adj e.1 g.1)) ∧
      HasProperEdgeColoring H (2*b) ∧
      (∀ a, HasProperEdgeColoring H a → 2*b ≤ a) ∧
      HasExactFractionalChromaticIndex H (↑(2*b : ℕ)) ∧
      (∀ a, HasListEdgeColoring H a → FoldList G b a) ∧
      (∀ a, FoldList G b a → 2 * (b : ℝ) + Real.sqrt b / 36020 ≤ (a : ℝ)) ∧
      (∀ a, HasListEdgeColoring H a → 2 * (b : ℝ) + Real.sqrt b / 36020 ≤ (a : ℝ)) ∧
      (1600000000 ≤ b → DistinctFailure H)

end SpecGate
end KahnDisproof
