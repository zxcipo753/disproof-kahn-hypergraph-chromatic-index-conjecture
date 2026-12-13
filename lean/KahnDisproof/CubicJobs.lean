module

public import KahnDisproof.CubicExpansion
public import KahnDisproof.Palette

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Cubic

variable {n b a : ℕ} (π : Net n)

abbrev Point (n : ℕ) := Slot × X n
abbrev Job (n b : ℕ) := Vtx n × Fin b

def star (v : Vtx n) := univ.image (fun i => (i,pin π v i))

def jobs (b : ℕ) : MultiHypergraph (Point n) (Job n b) := ⟨fun e => star π e.1⟩

theorem mem_star (v : Vtx n) (i : Slot) (x : X n) :
    (i,x) ∈ star π v ↔ pin π v i = x := by simp [star]

theorem triples (b : ℕ) : IsUniform (jobs π b) 3 := by
  intro e
  have hi : Function.Injective (fun i => (i,pin π e.1 i)) :=
    fun _ _ h => congrArg Prod.fst h
  change (star π e.1).card = 3
  rw [star,card_image_of_injective _ hi,card_univ,Fintype.card_option,Fintype.card_bool]

theorem pin_unique {v w : Vtx n} (hs : v.1 = w.1) {i : Slot}
    (he : pin π v i = pin π w i) : v = w := by
  rcases sides v with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;> rcases sides w with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · rw [pinL,pinL] at he; exact congrArg L he
  · exact ((show (0 : Fin 2) ≠ 1 by decide) hs).elim
  · exact ((show (1 : Fin 2) ≠ 0 by decide) hs).elim
  · rw [pinR,pinR] at he; exact congrArg R ((perm π i).symm.injective he)

theorem stars : Function.Injective (star π) := by
  intro v w h
  have eq (i) : pin π v i = pin π w i :=
    (mem_star π v i _).mp (by rw [h,mem_star])
  have impossible (x y : X n) (he : ∀ i, pin π (L x) i = pin π (R y) i) : False := by
    have same (i) : perm π i x = y := by
      have hi := he i
      rw [pinL,pinR] at hi
      exact (perm π i).eq_symm_apply.mp hi
    have heq : (none : Slot) = some true :=
      different π x ((same none).trans (same (some true)).symm)
    contradiction
  rcases sides v with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;> rcases sides w with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · exact pin_unique π rfl (eq none)
  · exact (impossible x y eq).elim
  · exact (impossible y x fun i => (eq i).symm).elim
  · exact pin_unique π rfl (eq none)

theorem copies (e : Job n b) : supportMultiplicity (jobs π b) e = b := by
  have he : univ.filter (fun f : Job n b => star π f.1 = star π e.1) =
      ({e.1} : Finset (Vtx n)) ×ˢ (univ : Finset (Fin b)) := by
    ext ⟨v, j⟩; simp [(stars π).eq_iff, eq_comm]
  unfold supportMultiplicity jobs
  simp only [he,card_product,card_singleton,card_univ,Fintype.card_fin,one_mul]

theorem conflict (e g : Job n b) :
    ¬ Disjoint ((jobs π b).support e) ((jobs π b).support g) ↔
      e.1 = g.1 ∨ (graph π).Adj e.1 g.1 := by
  rw [not_disjoint_iff]
  constructor
  · rintro ⟨⟨i,x⟩,he,hg⟩
    have h := ((mem_star π e.1 i x).mp he).trans ((mem_star π g.1 i x).mp hg).symm
    by_cases hs : e.1.1 = g.1.1
    · exact .inl (pin_unique π hs h)
    exact .inr ⟨hs,i,h⟩
  · rintro (he | ⟨_,i,h⟩)
    · exact ⟨(none,pin π g.1 none),(mem_star π _ _ _).mpr (by rw [he]),
        (mem_star π _ _ _).mpr rfl⟩
    · exact ⟨(i,pin π g.1 i),(mem_star π _ _ _).mpr h,(mem_star π _ _ _).mpr rfl⟩

theorem load (b : ℕ) (z : Point n) : vertexDeg (jobs π b) z = 2*b := by
  rcases z with ⟨i,x⟩
  let y := perm π i x
  have eq (v : Vtx n) : (i,x) ∈ star π v ↔ v ∈ ({L x,R y} : Finset (Vtx n)) := by
    rw [mem_star,mem_insert,mem_singleton]
    rcases sides v with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · rw [pinL]; simp [L,R]
    · rw [pinR,(perm π i).symm_apply_eq]
      simp [L,R,y]
  have rows : univ.filter (fun e : Job n b => (i,x) ∈ (jobs π b).support e) =
      ({L x,R y} : Finset (Vtx n)) ×ˢ (univ : Finset (Fin b)) := by
    ext e
    rw [mem_filter,mem_product]
    simp only [jobs,eq,mem_univ,true_and,and_true]
  have hn : L x ≠ R y := fun h =>
    (show (0 : Fin 2) ≠ 1 by decide) (congrArg Prod.fst h)
  rw [vertex_sum,mark_sum,rows,card_product,card_pair_eq_two_iff.mpr hn,
    card_univ,Fintype.card_fin]

theorem maximum (hn : 0 < n) (b : ℕ) : HasMaxDegree (jobs π b) (2*b) :=
  ⟨fun z => (load π b z).le,(none,⟨0,hn⟩,none),load π b _⟩

theorem ordinary (b : ℕ) : HasProperEdgeColoring (jobs π b) (2*b) := by
  refine ⟨fun e => finProdFinEquiv (e.1.1,e.2),fun e g hn he => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj (finProdFinEquiv.injective he)
  by_contra h'
  rcases (conflict π e g).mp h' with heq | adj
  · exact hn (Prod.ext heq h2)
  · exact adj.1 h1

theorem fractional (hn : 0 < n) (b : ℕ) :
    HasExactFractionalChromaticIndex (jobs π b) (↑(2*b : ℕ)) := by
  apply exact_of_degree (maximum π hn b)
  obtain ⟨c,hc⟩ := ordinary π b
  refine half_cover (fun i : Fin (2*b) × Bool => fun e => c e = i.1) ?_ ?_ ?_
  · intro i
    exact (assignment_bound _ _).mpr fun e g h he hg => hc e g h (he.trans hg.symm)
  · intro e
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_bool,smul_eq_mul,← mul_sum,sum_mark_eq,mul_one]
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm]

theorem project (A : Vtx n → Finset ℕ) (f : Job n b → ℕ) (hf : ∀ e, f e ∈ A e.1)
    (hp : ∀ e g, e ≠ g → f e = f g →
      Disjoint ((jobs π b).support e) ((jobs π b).support g)) :
    ∃ C : Vtx n → Finset ℕ, (∀ v, C v ⊆ A v ∧ (C v).card = b) ∧
      ∀ v w, (graph π).Adj v w → Disjoint (C v) (C w) := by
  refine ⟨fun v => univ.image (fun i => f (v,i)),fun v => ⟨?_,?_⟩,?_⟩
  · intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact hf (v,i)
  · have hi : Function.Injective (fun i => f (v,i)) := by
      intro i j h
      by_contra hn
      exact (conflict π (v,i) (v,j)).mpr (.inl rfl)
        (hp _ _ (fun h => hn (congrArg Prod.snd h)) h)
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  · intro v w adj
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,h⟩ := mem_image.mp hy
    exact (conflict π (v,i) (w,j)).mpr (.inr adj)
      (hp _ _ (fun h => adj.1 (congrArg (fun z : Job n b => z.1.1) h)) h.symm)

theorem fold_of_list (h : HasListEdgeColoring (jobs π b) a) : FoldList (graph π) b a := by
  intro A hA
  obtain ⟨f,hf,hp⟩ := h (fun e => A e.1) (fun e => hA e.1)
  exact project π A f hf hp

end KahnDisproof.Cubic
