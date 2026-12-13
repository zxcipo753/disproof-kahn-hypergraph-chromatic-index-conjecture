module

public import KahnDisproof.Split
public import KahnDisproof.Sampling
public import KahnDisproof.Pure
public import KahnDisproof.Transfer
public import KahnDisproof.Cap
public import KahnDisproof.Asymptotics
public import KahnDisproof.CubicExcess

@[expose] public section

/-!
The two constructions give the triple results. Padding uses the old
support as the new vertex identifier, preserving all parallel copies.
One fixed positive error tolerance contradicts each asymptotic bound.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof

open Gadget

theorem kahn_disproof_triples : SpecGate.kahn_disproof_triples := by
  intro q hq
  let k := full q
  obtain ⟨hd,h₂,h₃,hf⟩ := parameters k (fun _ _ => rfl)
  exact ⟨KahnVert q, Job k, inferInstance, inferInstance, inferInstance, inferInstance,
    kahnHypergraph q hq, uniform k, hd, h₂, h₃, hf,
    fun _ hc => full_bound hq hc, fun _ hc => full_bound hq (list_to_proper hc)⟩

theorem kahn_heavy_light_split : SpecGate.kahn_heavy_light_split := by
  intro q hq
  obtain ⟨hd,h₂,h₃,hf⟩ := parameters (trim q) (trim_retained q)
  exact ⟨KahnVert q, Job (trim q), inferInstance, inferInstance, inferInstance, inferInstance,
    G q, uniform _, hd, h₂, h₃, hf, multiplicities, fun _ h => trimmed_bound hq h,
    fun _ h => trimmed_bound hq (list_to_proper h),
    fun h => ⟨heavy_exact q, heavy_color h, heavy_incidence h, light_simple h, light_linear h,
      light_exact h, light_list h⟩⟩

namespace Padding

variable {V E : Type} [DecidableEq V] (t : ℕ)

abbrev Ground (V : Type) (t : ℕ) := V ⊕ (Finset V × Fin t)

def grow (S : Finset V) : Finset (Ground V t) :=
  S.image Sum.inl ∪ (univ : Finset (Fin t)).image (fun i => Sum.inr (S,i))

def pad (H : MultiHypergraph V E) : MultiHypergraph (Ground V t) E :=
  ⟨fun e => grow t (H.support e)⟩

theorem grow_size (S : Finset V) : (grow t S).card = S.card + t := by
  have hd : Disjoint (S.image (Sum.inl : V → Ground V t))
      (univ.image (fun i : Fin t => (Sum.inr (S,i) : Ground V t))) := by
    refine disjoint_left.mpr fun {x} hx hy => ?_
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    simp at hy
  have hi : Function.Injective (Sum.inl : V → Ground V t) := fun _ _ h => Sum.inl.inj h
  have hj : Function.Injective (fun i : Fin t => (Sum.inr (S,i) : Ground V t)) :=
    fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)
  rw [grow, card_union_of_disjoint hd, card_image_of_injective _ hi,
    card_image_of_injective _ hj, card_univ, Fintype.card_fin]

theorem grow_mem (S : Finset V) (x : V) : Sum.inl x ∈ grow t S ↔ x ∈ S := by
  simp [grow]

theorem grow_disjoint (S T : Finset V) (hS : S.Nonempty) :
    Disjoint (grow t S) (grow t T) ↔ Disjoint S T := by
  constructor
  · intro h
    exact disjoint_left.mpr fun {x} hs ht =>
      disjoint_left.mp h ((grow_mem t S x).mpr hs) ((grow_mem t T x).mpr ht)
  · intro h
    refine disjoint_left.mpr fun {x} hx hy => ?_
    rcases x with v | ⟨R,i⟩
    · exact disjoint_left.mp h ((grow_mem t S v).mp hx) ((grow_mem t T v).mp hy)
    · simp [grow] at hx hy
      obtain ⟨v,hv⟩ := hS
      have he : S = T := by grind
      exact disjoint_left.mp h hv (he ▸ hv)

variable {H : MultiHypergraph V E}

theorem support_nonempty (hu : IsUniform H 3) (e : E) : (H.support e).Nonempty :=
  card_pos.mp (by rw [hu e]; decide)

theorem proper_back (hu : IsUniform H 3) {a : ℕ}
    (hc : HasProperEdgeColoring (pad t H) a) : HasProperEdgeColoring H a := by
  obtain ⟨c,hc⟩ := hc
  exact ⟨c, fun e f hn he => (grow_disjoint t _ _ (support_nonempty hu e)).mp (hc e f hn he)⟩

theorem fractional [DecidableEq E] (hu : IsUniform H 3) {F : ℝ}
    (hf : HasFractionalEdgeColoring H F) : HasFractionalEdgeColoring (pad t H) F := by
  obtain ⟨I,w,hM,hc,hs⟩ := hf
  refine ⟨I,w,fun M hm => ⟨?_,(hM M hm).2⟩,hc,hs⟩
  intro e he f he' hn
  exact (grow_disjoint t _ _ (support_nonempty hu e)).mpr ((hM M hm).1 e he f he' hn)

theorem preserve [Fintype E] (hu : IsUniform H 3) (S : Finset V) (hs : S.card = 3) :
    degOn H S ≤ degOn (pad t H) (grow t S) := by
  refine card_le_card fun e he => ?_
  have heq : S = H.support e :=
    eq_of_subset_of_card_le (mem_filter.mp he).2 (by rw [hu e, hs])
  apply mem_filter.mpr
  rw [heq]
  exact ⟨mem_univ _,Subset.rfl⟩

end Padding

theorem kahn_disproof_all_uniformities : SpecGate.kahn_disproof_all_uniformities := by
  intro k hk q hq
  obtain ⟨V,E,fv,dv,fe,de,H,hu,_,_,h₃,hf,hc,_⟩ := kahn_disproof_triples q hq
  let t := k - 3
  have ht : 3 + t = k := by unfold t; omega
  have unif : IsUniform (Padding.pad t H) k := by
    intro e
    exact (Padding.grow_size t (H.support e)).trans (by rw [hu e, ht])
  obtain ⟨S,hs,hd⟩ := h₃.2
  have hsup : 3 * q ≤ degOn (Padding.pad t H) (Padding.grow t S) := by
    rw [← hd]; exact Padding.preserve t hu S hs
  have hsize : (Padding.grow t S).card = k := by rw [Padding.grow_size,hs,ht]
  obtain ⟨hm,hj,hf'⟩ := saturated_support (Padding.fractional t hu hf.1) (Padding.grow t S)
    hsize (by omega) hsup
  exact ⟨Padding.Ground V t, E, inferInstance, inferInstance, fe, de, Padding.pad t H,
    unif, hm, hj, hf', fun a ha => hc a (Padding.proper_back t hu ha),
    fun a ha => hc a (Padding.proper_back t hu (list_to_proper ha))⟩

theorem gap_contradiction {D a : ℕ} (hd : 0 < D)
    (hl : 247737604 * D ≤ 247737603 * a)
    (hu : (a : ℝ) ≤ (1 + 1 / 500000000) * (D : ℝ)) : False := by
  have h₁ : (247737604 : ℝ) * D ≤ 247737603 * a := by exact_mod_cast hl
  have h₂ : (0 : ℝ) < D := by exact_mod_cast hd
  linarith

theorem kahn_conjecture_false : SpecGate.kahn_conjecture_false := by
  intro k hk
  constructor <;> intro h <;>
    obtain ⟨F₀,h₀⟩ := h (1 / 500000000) (by norm_num) <;>
    let q := max 2 ⌈F₀ / 3⌉₊
  all_goals
    have hq : 2 ≤ q := le_max_left _ _
    have hb : F₀ ≤ (↑(3 * q : ℕ) : ℝ) := by
      have h₁ := Nat.le_ceil (F₀ / 3)
      have h₂ : (↑⌈F₀ / 3⌉₊ : ℝ) ≤ q := by exact_mod_cast (le_max_right 2 ⌈F₀ / 3⌉₊)
      push_cast
      linarith
    obtain ⟨V,E,fv,dv,fe,de,H,hu,_,_,hf,hp,hl⟩ :=
      kahn_disproof_all_uniformities k hk q hq
    obtain ⟨a,ha,ht⟩ := h₀ V E H _ hu hf hb
    apply gap_contradiction (by omega : 0 < 3 * q) _ ht
    first | exact hp a ha | exact hl a ha

theorem kahn_list_sampling_upper_bound : SpecGate.kahn_list_sampling_upper_bound :=
  Sampling.coloring

theorem kahn_pure_large_multiplicities : SpecGate.kahn_pure_large_multiplicities :=
  Pure.existence

theorem kahn_transfer_lemma : SpecGate.kahn_transfer_lemma :=
  Replacement.existence

theorem kahn_prescribed_codegrees_replication : SpecGate.kahn_prescribed_codegrees_replication :=
  Digit.cap

theorem kahn_shorter_addresses_vertex_bound : SpecGate.kahn_shorter_addresses_vertex_bound :=
  Digit.shorter

theorem kahn_subexponential_linear_excess : SpecGate.kahn_subexponential_linear_excess :=
  Digit.subexponential

theorem kahn_polynomial_size_near_linear_excess : SpecGate.kahn_polynomial_size_near_linear_excess :=
  Digit.polynomial

theorem kahn_cubic_expander_list_excess : SpecGate.kahn_cubic_expander_list_excess :=
  Cubic.existence

end KahnDisproof
