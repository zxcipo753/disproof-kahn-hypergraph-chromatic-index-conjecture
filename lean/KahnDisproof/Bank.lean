module

public import KahnDisproof.ArrayColor
public import KahnDisproof.Blocks

@[expose] public section

/-!
The four kinds of points are old points, central rows, columns and
private points. The block index is independent of the entry weight,
which can be zero.
-/

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Replacement

variable {V X Y : Type} [DecidableEq V] {r : ℕ}

abbrev Ground (V X : Type) (r : ℕ) :=
  V ⊕ (X × Fin 3 × Fin r) ⊕ (X × Fin 3 × Fin r) ⊕ (X × Entry r)
abbrev Block (Y X : Type) (r : ℕ) := Y ⊕ (X × Fin r) ⊕ (X × Entry r)

def old (v : V) : Ground V X r := .inl v
def point (x : X) (j : Fin 3) (i : Fin r) : Ground V X r := .inr (.inl (x,j,i))
def col (x : X) (j : Fin 3) (i : Fin r) : Ground V X r := .inr (.inr (.inl (x,j,i)))
def priv (x : X) (e : Entry r) : Ground V X r := .inr (.inr (.inr (x,e)))

variable (U : Y → Finset V) (p : X → Fin 3 → V)

def base : Y ⊕ X → Finset V := Sum.elim U (fun x => univ.image (p x))

def baseWeight (w : X → ℕ) : Y ⊕ X → ℕ := Sum.elim (fun _ => 1) w

def rowPt (x : X) (j : Fin 3) : Row r → Ground V X r
  | none => old (p x j)
  | some i => point x j i

def hub (x : X) (i : Fin r) : Finset (Ground V X r) := univ.image fun j => point x j i
def wire (x : X) (j : Fin 3) (i : Fin r) (k : Row r) : Finset (Ground V X r) :=
  {rowPt p x j k,col x j i,priv x (j,i,k)}

def support : Block Y X r → Finset (Ground V X r)
  | .inl y => (U y).image old
  | .inr (.inl (x,i)) => hub x i
  | .inr (.inr (x,j,i,k)) => wire p x j i k

def weight [NeZero r] (D u : ℕ) (w : X → ℕ) : Block Y X r → ℕ
  | .inl _ => 1
  | .inr (.inl (x,i)) => group (w x) u i
  | .inr (.inr (x,_,i,k)) => matrix D u (w x) (some i) k

theorem uniform (h : ∀ y, (U y).card = 3) (e : Block Y X r) :
    (support U p e).card = 3 := by
  rcases e with y | (⟨x,i⟩ | ⟨x,j,i,k⟩)
  · rw [support, card_image_of_injective _ (show Function.Injective (old (X := X) (r := r) (V := V))
      from fun _ _ he => Sum.inl.inj he),h]
  · have hi : Function.Injective (fun j => point (V := V) x j i) := by
      intro j k he; simpa [point] using he
    rw [support,hub,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  · cases k <;> simp [support,wire,rowPt,old,point,col,priv]

omit [DecidableEq V] in
theorem rows_inj
    (x y : X) (j l : Fin 3) (s t : Row r) (h : rowPt p x j s = rowPt p y l t) :
    (s = none ∧ t = none ∧ p x j = p y l) ∨ (x = y ∧ j = l ∧ s = t) := by
  cases s <;> cases t <;> simp [rowPt,old,point] at h ⊢ <;> tauto

omit [DecidableEq V] in
theorem row_unique (x : X) (j : Fin 3) :
    Function.Injective (rowPt p x j (r := r)) := by
  intro s t; cases s <;> cases t <;> simp [rowPt,old,point]

set_option maxHeartbeats 800000 in
theorem linear (hl : ∀ y z, y ≠ z → (U y ∩ U z).card ≤ 1)
    (e f : Block Y X r) (hn : e ≠ f) : (support U p e ∩ support U p f).card ≤ 1 := by
  have crossing (y : Y) (x : X) (j : Fin 3) (i : Fin r) (t : Row r) :
      ((U y).image old ∩ wire p x j i t).card ≤ 1 := by
    refine card_le_one.mpr fun v hv w hw => ?_
    simp only [mem_inter,mem_image,wire,mem_insert,mem_singleton] at hv hw
    obtain ⟨⟨a,_,rfl⟩,ha⟩ := hv
    obtain ⟨⟨b,_,rfl⟩,hb⟩ := hw
    simp [old,col,priv] at ha hb
    exact ha.trans hb.symm
  have meet (x y : X) (j : Fin 3) (i k : Fin r) (t : Row r) :
      (hub x i ∩ wire p y j k t).card ≤ 1 := by
    refine card_le_one.mpr fun v hv w hw => ?_
    simp only [mem_inter,hub,mem_image,wire,mem_insert,mem_singleton] at hv hw
    obtain ⟨⟨a,_,rfl⟩,ha⟩ := hv
    obtain ⟨⟨b,_,rfl⟩,hb⟩ := hw
    simp [point,col,priv] at ha hb
    exact ha.trans hb.symm
  rcases e with y | (⟨x,i⟩ | ⟨x,j,i,t⟩) <;>
    rcases f with z | (⟨w,k⟩ | ⟨w,l,k,s⟩)
  · apply card_le_one.mpr
    intro v hv u hu
    simp only [support,mem_inter,mem_image,old] at hv hu
    obtain ⟨⟨a,ha,rfl⟩,⟨b,hb,h₁⟩⟩ := hv
    obtain ⟨⟨c,hc,rfl⟩,⟨d,hd,h₂⟩⟩ := hu
    obtain rfl := Sum.inl.inj h₁
    obtain rfl := Sum.inl.inj h₂
    have h := card_le_one.mp (hl y z (fun he => hn (congrArg Sum.inl he)))
    exact congrArg Sum.inl (@h _ (mem_inter.mpr ⟨ha,hb⟩) _ (mem_inter.mpr ⟨hc,hd⟩))
  · apply card_le_one.mpr
    intro v hv
    simp only [support,hub,mem_inter,mem_image,old,point] at hv
    grind
  · exact crossing _ _ _ _ _
  · apply card_le_one.mpr
    intro v hv
    simp only [support,hub,mem_inter,mem_image,old,point] at hv
    grind
  · apply card_le_one.mpr
    intro v hv
    simp only [support,hub,mem_inter,mem_image,point] at hv
    grind
  · exact meet _ _ _ _ _ _
  · rw [inter_comm]; exact crossing _ _ _ _ _
  · rw [inter_comm]; exact meet _ _ _ _ _ _
  · apply card_le_one.mpr
    intro v hv u hu
    simp only [support,wire,mem_inter,mem_insert,mem_singleton] at hv hu
    have h₁ : rowPt p x j t ≠ col w l k := by cases t <;> simp [rowPt,old,point,col]
    have h₂ : rowPt p w l s ≠ col x j i := by cases s <;> simp [rowPt,old,point,col]
    have h₃ : rowPt p x j t ≠ priv w (l,k,s) := by cases t <;> simp [rowPt,old,point,priv]
    have h₄ : rowPt p w l s ≠ priv x (j,i,t) := by cases s <;> simp [rowPt,old,point,priv]
    have hr := row_unique p (r := r) x j
    have hru : rowPt p x j t = rowPt p x j s → t = s := fun h => hr h
    unfold col priv at *
    grind

theorem injective (h : ∀ y, (U y).card = 3)
    (hl : ∀ y z, y ≠ z → (U y ∩ U z).card ≤ 1) :
    Function.Injective (support U p (r := r)) := by
  intro e f he
  by_contra hn
  have ht := linear U p hl e f hn
  rw [he,inter_self,uniform U p h] at ht
  omega

def missing (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

theorem missing_ne : ∀ a b, missing a b ≠ a ∧ missing a b ≠ b := by decide

theorem missing_all : ∀ a b : Fin 3, a ≠ b → ∀ i, i = a ∨ i = b ∨ i = missing a b :=
  by decide

def part (π : V → Fin 3) : Ground V X r → Fin 3
  | .inl v => π v
  | .inr (.inl (_,j,_)) => j
  | .inr (.inr (.inl (x,j,_))) => missing j (π (p x j))
  | .inr (.inr (.inr (x,j,_,k))) =>
    missing (if k = none then π (p x j) else j) (missing j (π (p x j)))

theorem rainbow {W : Type} [DecidableEq W] (f : W → Fin 3) (x y z : W)
    (h : f x ≠ f y) (hz : f z = missing (f x) (f y)) (j : Fin 3) :
    ∃! v, v ∈ ({x,y,z} : Finset W) ∧ f v = j := by
  have hx := (missing_ne (f x) (f y)).1
  have hy := (missing_ne (f x) (f y)).2
  rcases missing_all _ _ h j with hj | hj | hj
  · exact ⟨x,⟨by simp,hj.symm⟩,by simp only [mem_insert,mem_singleton]; grind⟩
  · exact ⟨y,⟨by simp,hj.symm⟩,by simp only [mem_insert,mem_singleton]; grind⟩
  · exact ⟨z,⟨by simp,hz.trans hj.symm⟩,by simp only [mem_insert,mem_singleton]; grind⟩

theorem trip (π : V → Fin 3) (ht : ∀ y j, ∃! v, v ∈ U y ∧ π v = j)
    (e : Block Y X r) (j : Fin 3) : ∃! v, v ∈ support U p e ∧ part p π v = j := by
  rcases e with y | (⟨x,i⟩ | ⟨x,k,i,t⟩)
  · obtain ⟨v,⟨hv,hj⟩,hu⟩ := ht y j
    refine ⟨old v,⟨mem_image_of_mem old hv,hj⟩,?_⟩
    rintro z ⟨hm,he⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hm
    exact congrArg old (hu w ⟨hw,he⟩)
  · refine ⟨point x j i,⟨mem_image_of_mem _ (mem_univ j),rfl⟩,?_⟩
    rintro z ⟨hm,he⟩
    obtain ⟨l,_,rfl⟩ := mem_image.mp hm
    change l = j at he
    rw [he]
  · apply rainbow
    · cases t
      · exact Ne.symm (missing_ne k (π (p x k))).2
      · exact Ne.symm (missing_ne k (π (p x k))).1
    · cases t <;> rfl

end KahnDisproof.Replacement
