module

public import KahnDisproof.Bank

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Replacement

variable {V X Y : Type} [DecidableEq V] {r D u b a s : ℕ}
variable {U : Y → Finset V} {p : X → Fin 3 → V} {w : X → ℕ}

theorem base_hit (p : X → Fin 3 → V) (x : X) (j : Fin 3) :
    p x j ∈ univ.image (p x) := mem_image_of_mem _ (mem_univ _)

variable [NeZero r]

def lifted (C : Y ⊕ X → Finset (Fin a))
    (K : ∀ x, Layout D u (w x) b a r (C (.inr x))) :
    Block Y X r → Finset (Fin a)
  | .inl y => C (.inl y)
  | .inr (.inl (x,i)) => (K x).cell none (some i)
  | .inr (.inr (x,_,i,k)) => (K x).cell (some i) k

set_option maxHeartbeats 800000 in
theorem lift_color (hp : ∀ x, Function.Injective (p x))
    (hu : u ≤ D) (hm : ∀ x, w x ≤ D) (hr : D ≤ r * u) (ha : b * D ≤ a)
    (hc : Palettes (base U p) (baseWeight w) b a) :
    Palettes (support U p) (weight D u w (r := r)) b a := by
  obtain ⟨C,hsize,hC⟩ := hc
  let K := fun x => Classical.choice (arrange hu (hm x) hr ha (C (.inr x)) (hsize (.inr x)))
  have cross (y : Y) (x : X) (j : Fin 3) (i : Fin r) (k : Row r)
      (v : Ground V X r) (hy : v ∈ (U y).image old) (hv : v ∈ wire p x j i k) :
      Disjoint (C (.inl y)) ((K x).cell (some i) k) := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    cases k with
    | none =>
      have he : z = p x j := by simpa [wire,rowPt,old,col,priv] using hv
      subst z
      exact Disjoint.mono_right ((K x).old i)
        (hC (.inl y) (.inr x) (by simp) _ hz (base_hit p x j))
    | some l => simp [wire,rowPt,point,old,col,priv] at hv
  have meet (x y : X) (j : Fin 3) (i l : Fin r) (k : Row r)
      (v : Ground V X r) (hi : v ∈ hub x i) (hv : v ∈ wire p y j l k) :
      Disjoint ((K x).cell none (some i)) ((K y).cell (some l) k) := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    cases k with
    | none => simp [wire,rowPt,point,old,col,priv] at hv
    | some t =>
      simp [wire,rowPt,point,col,priv] at hv
      obtain ⟨rfl,rfl,rfl⟩ := hv
      exact (K _).row _ _ _ (by simp)
  refine ⟨lifted C K,?_,?_⟩
  · rintro (y | (⟨x,i⟩ | ⟨x,j,i,k⟩))
    · exact hsize (.inl y)
    · exact (K x).size none (some i)
    · exact (K x).size (some i) k
  · intro e f hn v he hf
    rcases e with y | (⟨x,i⟩ | ⟨x,j,i,t⟩) <;>
      rcases f with z | (⟨w',k⟩ | ⟨w',l,k,s⟩)
    · obtain ⟨a',ha',rfl⟩ := mem_image.mp he
      obtain ⟨b',hb',hh⟩ := mem_image.mp hf
      obtain rfl := Sum.inl.inj hh
      exact hC (.inl y) (.inl z) (by grind) _ ha' hb'
    · simp only [support,hub,mem_image,point,old] at he hf
      grind
    · exact cross _ _ _ _ _ v he hf
    · simp only [support,hub,mem_image,point,old] at he hf
      grind
    · simp only [support,hub,mem_image,point] at he hf
      grind
    · exact meet _ _ _ _ _ _ v he hf
    · exact (cross _ _ _ _ _ v hf he).symm
    · exact (meet _ _ _ _ _ _ v hf he).symm
    · change Disjoint ((K x).cell (some i) t) ((K w').cell (some k) s)
      have alt : rowPt p x j t = rowPt p w' l s ∨ (x = w' ∧ j = l ∧ i = k) := by
        simp only [support,wire,mem_insert,mem_singleton] at he hf
        have h₁ : rowPt p x j t ≠ col w' l k := by cases t <;> simp [rowPt,old,point,col]
        have h₂ : rowPt p w' l s ≠ col x j i := by cases s <;> simp [rowPt,old,point,col]
        have h₃ : rowPt p x j t ≠ priv w' (l,k,s) := by cases t <;> simp [rowPt,old,point,priv]
        have h₄ : rowPt p w' l s ≠ priv x (j,i,t) := by cases s <;> simp [rowPt,old,point,priv]
        unfold col priv at *
        grind
      rcases alt with hr' | ⟨rfl,rfl,rfl⟩
      · rcases rows_inj p _ _ _ _ _ _ hr' with ⟨rfl,rfl,hp'⟩ | ⟨rfl,rfl,rfl⟩
        · by_cases h : x = w'
          · subst w'
            have hj := hp x hp'
            exact (K x).row _ _ _ (by grind)
          · exact Disjoint.mono ((K x).old _) ((K w').old _)
              (hC (.inr x) (.inr w') (by simp [h]) _ (base_hit p x j)
                (hp'.symm ▸ base_hit p w' l))
        · exact (K _).row _ _ _ (by grind)
      · exact (K _).column _ _ _ (by grind)

def partialPalette (C : Block Y X r → Finset (Fin a)) : Y ⊕ X → Finset (Fin a)
  | .inl y => C (.inl y)
  | .inr x => common (fun e => C (.inr (.inr (x,e))))

omit [NeZero r] in
theorem partial_ok {C : Block Y X r → Finset (Fin a)} (hc : Compatible (support U p) C) :
    Compatible (base U p) (partialPalette C) := by
  have witness (x : X) (v : V) (hv : v ∈ univ.image (p x))
      (c : Fin a) (h : c ∈ partialPalette C (.inr x)) :
      ∃ e, old v ∈ support U p (.inr (.inr (x,e))) ∧ c ∈ C (.inr (.inr (x,e))) := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    obtain ⟨i,hi⟩ := (mem_filter.mp h).2 j
    exact ⟨(j,i,none),mem_insert_self ..,hi⟩
  intro e f hn v he hf
  refine disjoint_left.mpr fun {c} ha hb => ?_
  rcases e with y | x <;> rcases f with z | w'
  · exact disjoint_left.mp (hc (.inl y) (.inl z) (by grind) (old v)
      (mem_image_of_mem _ he) (mem_image_of_mem _ hf)) ha hb
  · obtain ⟨k,hk,ht⟩ := witness _ _ hf _ hb
    exact disjoint_left.mp (hc (.inl y) (.inr (.inr (w',k))) (by simp) (old v)
      (mem_image_of_mem _ he) hk) ha ht
  · obtain ⟨k,hk,ht⟩ := witness _ _ he _ ha
    exact disjoint_left.mp (hc (.inr (.inr (x,k))) (.inl z) (by simp) (old v)
      hk (mem_image_of_mem _ hf)) ht hb
  · obtain ⟨i,hi,ht⟩ := witness _ _ he _ ha
    obtain ⟨j,hj,hu⟩ := witness _ _ hf _ hb
    exact disjoint_left.mp (hc (.inr (.inr (x,i))) (.inr (.inr (w',j)))
      (by grind) (old v) hi hj) ht hu

theorem project_color [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (hy : ∀ y, (U y).card = 3) (hp : ∀ x, Function.Injective (p x))
    (hs : ∀ v, (∑ x, mark (v ∈ univ.image (p x))) ≤ s)
    (hu : u ≤ D) (hm : ∀ x, w x ≤ D) (hr : D ≤ r * u)
    (hc : Palettes (support U p) (weight D u w (r := r)) b a) :
    Palettes (base U p) (baseWeight w) b (a + 9 * s * r * (a - b * D)) := by
  obtain ⟨C,hsize,hC⟩ := hc
  let k := 3 * r * (a - b * D)
  have loss (x : X) : b * w x ≤ (partialPalette C (.inr x)).card + k := by
    let z := fun i => C (.inr (.inl (x,i)))
    let E := fun e => C (.inr (.inr (x,e)))
    refine project hu (hm x) hr z E (fun i => hsize (.inr (.inl (x,i))))
      (fun j i l => hsize (.inr (.inr (x,j,i,l)))) ?_ ?_ ?_
    · intro j i l t hn
      exact hC (.inr (.inr (x,j,i,l))) (.inr (.inr (x,j,i,t))) (by simp [hn])
        (col x j i) (mem_insert_of_mem (mem_insert_self ..))
        (mem_insert_of_mem (mem_insert_self ..))
    · intro j i t l hn
      exact hC (.inr (.inr (x,j,i,l))) (.inr (.inr (x,j,t,l))) (by simp [hn])
        (rowPt p x j l) (mem_insert_self ..) (mem_insert_self ..)
    · intro j i l
      exact hC (.inr (.inl (x,l))) (.inr (.inr (x,j,i,some l))) (by simp)
        (point x j l) (mem_image_of_mem _ (mem_univ j)) (mem_insert_self ..)
  have hb : ∀ i, (base U p i).card = 3 := by
    rintro (y | x)
    · exact hy _
    · change (univ.image (p x)).card = 3
      rw [card_image_of_injective _ (hp x),card_univ,Fintype.card_fin]
  rw [show 9 * s * r * (a - b * D) = 3 * (s * k) by unfold k; ring]
  apply finish_palette hb _ (partial_ok hC)
  intro v
  have good (y : Y) : (partialPalette C (.inl y)).card = b * baseWeight w (.inl y) :=
    hsize (.inl y)
  rw [Fintype.sum_sum_type]
  simp only [good,Nat.sub_self,mul_zero,sum_const_zero,zero_add]
  apply le_trans _ (Nat.mul_le_mul_right k (hs v))
  rw [sum_mul]
  refine sum_le_sum fun x _ => Nat.mul_le_mul_left _ ?_
  exact Nat.sub_le_iff_le_add'.mpr (loss x)

end KahnDisproof.Replacement
