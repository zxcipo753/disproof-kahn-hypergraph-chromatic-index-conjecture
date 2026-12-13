module

public import KahnDisproof.CubicJobs
public import KahnDisproof.HalfSample

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Cubic

variable {b n : ℕ}

def atSide (s : Bool) (x : X n) := if s then L x else R x

def node (c : Bool) (j : Fin n) (t : Fin 17) (s : Bool) :=
  atSide s (j,some (c,t))

def test (j : Fin n) (s : Bool) := atSide s (j,none)

abbrev Use (n b : ℕ) := Bool → Vtx n → Finset (U b)

structure Selection (π : Net n) (S : Fin n → Half b) (T : Half b)
    (r : ℕ) (A : Use n b) : Prop where
  sep : ∀ c v w, (graph π).Adj v w → Disjoint (A c v) (A c w)
  quota : ∀ c j t s, (A c (node c j t s)).card ≤ b ∧ b ≤ (A c (node c j t s)).card + r
  readout : ∀ j s, b ≤ (A true (test j s) ∩ (S j).val).card +
    (A false (test j s) ∩ T.val).card + r

abbrev Ink (b r : ℕ) := (Bool × U b) ⊕ Fin r

def code (b r : ℕ) (z : Ink b r) := (Fintype.equivFin (Ink b r) z).val

theorem code_inj (b r : ℕ) : Function.Injective (code b r) :=
  Fin.val_injective.comp (Fintype.equivFin _).injective

def paint (r : ℕ) (c : Bool) (u : U b) := code b r (.inl (c,u))

def extras (b r : ℕ) := univ.image (fun i => code b r (.inr i))

theorem injective (r : ℕ) (c : Bool) : Function.Injective (paint (b := b) r c) :=
  fun _ _ h => congrArg Prod.snd (Sum.inl.inj (code_inj b r h))

theorem extra_card (b r : ℕ) : (extras b r).card = r := by
  have hi : Function.Injective (fun i => code b r (.inr i)) :=
    fun _ _ h => Sum.inr.inj (code_inj b r h)
  rw [extras,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem extra_disjoint (r : ℕ) (c : Bool) (F : Finset (U b)) :
    Disjoint (F.image (paint r c)) (extras b r) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨i,_,he⟩ := mem_image.mp hy
  cases code_inj b r he

variable (S : Fin n → Half b) (T : Half b) (r : ℕ)

def lists (v : Vtx n) : Finset ℕ :=
  let z := (encode n).symm v.2
  (match z.2 with
   | none => (S z.1).val.image (paint r true) ∪ T.val.image (paint r false)
   | some (c,_) => univ.image (paint (b := b) r c)) ∪ extras b r

theorem node_list (c : Bool) (j : Fin n) (t : Fin 17) (s : Bool) :
    lists S T r (node c j t s) = univ.image (paint (b := b) r c) ∪ extras b r := by
  cases s <;> simp [lists,node,atSide,L,R]

theorem test_list (j : Fin n) (s : Bool) :
    lists S T r (test j s) =
      ((S j).val.image (paint r true) ∪ T.val.image (paint r false)) ∪ extras b r := by
  cases s <;> simp [lists,test,atSide,L,R]

theorem types (v : Vtx n) :
    (∃ c j t s, v = node c j t s) ∨ ∃ j s, v = test j s := by
  rcases sides v with ⟨⟨j,_ | ⟨c,t⟩⟩,rfl⟩ | ⟨⟨j,_ | ⟨c,t⟩⟩,rfl⟩
  · exact .inr ⟨j,true,rfl⟩
  · exact .inl ⟨c,j,t,true,rfl⟩
  · exact .inr ⟨j,false,rfl⟩
  · exact .inl ⟨c,j,t,false,rfl⟩

theorem list_size (v : Vtx n) : (lists S T r v).card = 2*b+r := by
  rcases types v with ⟨c,j,t,s,rfl⟩ | ⟨j,s,rfl⟩
  · rw [node_list,card_union_of_disjoint (extra_disjoint _ _ _),
      card_image_of_injective _ (injective _ _),extra_card,card_univ,Fintype.card_fin]
  have hd : Disjoint ((S j).val.image (paint r true)) (T.val.image (paint r false)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨w,_,he⟩ := mem_image.mp hy
    have heq : false = true := congrArg Prod.fst (Sum.inl.inj (code_inj b r he))
    contradiction
  rw [test_list,card_union_of_disjoint (disjoint_union_left.mpr
    ⟨extra_disjoint _ _ _,extra_disjoint _ _ _⟩),card_union_of_disjoint hd,
    card_image_of_injective _ (injective _ _),card_image_of_injective _ (injective _ _),
    extra_card,size,size,two_mul]

def readColors (r : ℕ) (C : Vtx n → Finset ℕ) : Use n b :=
  fun c v => univ.filter fun u => paint r c u ∈ C v

theorem extract (π : Net n) (C : Vtx n → Finset ℕ)
    (hc : ∀ v, C v ⊆ lists S T r v ∧ (C v).card = b)
    (hp : ∀ v w, (graph π).Adj v w → Disjoint (C v) (C w)) :
    Selection π S T r (readColors (b := b) r C) := by
  let A : Use n b := readColors r C
  have keep (c : Bool) (v : Vtx n) (F : Finset (U b)) {x : ℕ}
      (hx : x ∈ C v) (he : x ∈ F.image (paint r c)) :
      x ∈ (A c v ∩ F).image (paint r c) := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨u,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,hu⟩,rfl⟩
  constructor
  · intro c v w adj
    exact disjoint_left.mpr fun {_} hx hy =>
      disjoint_left.mp (hp _ _ adj) (mem_filter.mp hx).2 (mem_filter.mp hy).2
  · intro c j t s
    let v := node c j t s
    have hu : (A c v).image (paint r c) ⊆ C v := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hu).2
    have hl : C v ⊆ (A c v).image (paint r c) ∪ extras b r := by
      intro x hx
      have he := (hc (node c j t s)).1 hx
      rw [node_list] at he
      rcases mem_union.mp he with h | h
      · exact mem_union_left _ (by simpa using keep c v univ hx h)
      exact mem_union_right _ h
    have h₁ := card_le_card hu
    have h₂ := (card_le_card hl).trans (card_union_le _ _)
    rw [card_image_of_injective _ (injective _ _),(hc v).2] at h₁ h₂
    rw [extra_card] at h₂
    exact ⟨h₁,h₂⟩
  · intro j s
    let v := test j s
    let F := (A true v ∩ (S j).val).image (paint r true)
    let G := (A false v ∩ T.val).image (paint r false)
    have hl : C v ⊆ (F ∪ G) ∪ extras b r := by
      intro x hx
      have he := (hc (test j s)).1 hx
      rw [test_list] at he
      rcases mem_union.mp he with h | h
      · rcases mem_union.mp h with h' | h'
        · exact mem_union_left _ (mem_union_left _ (keep true v _ hx h'))
        exact mem_union_left _ (mem_union_right _ (keep false v _ hx h'))
      exact mem_union_right _ h
    have h₁ := ((card_le_card hl).trans (card_union_le _ _)).trans
      (Nat.add_le_add (card_union_le F G) le_rfl)
    unfold F G at h₁
    rw [(hc v).2,extra_card,card_image_of_injective _ (injective _ _),
      card_image_of_injective _ (injective _ _)] at h₁
    exact h₁

end KahnDisproof.Cubic
