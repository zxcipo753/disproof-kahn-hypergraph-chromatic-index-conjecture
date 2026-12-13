module

public import KahnDisproof.DigitModel

@[expose] public section

noncomputable section
open scoped Classical
open Finset

namespace KahnDisproof.Digit

open Tests Ports Petersen

def times (twice : Bool) : ℕ := if twice then 2 else 1
def len (twice h : Bool) := if twice then 2 * units h else units h + h.toNat
def useNode (t h : Bool) (j : Fin (len t h)) := decide (j.val < times t * units h)
def fourColor : Ed → ℕ := ![0,1,0,1,2,0,1,1,2,0,3,3,3,3,3]

def play : ∀ t h : Bool, Fin (len t h) → Finset Ed
  | true,true,j => petersenMatching j
  | false,true,j => univ.filter (fun e => fourColor e = j.val)
  | _,false,_ => petersenMatching 0

theorem uses (t h : Bool) :
    (∑ j, mark (useNode t h j = true)) = times t * units h := by
  rw [mark_sum]
  cases t <;> cases h <;> decide +kernel

theorem lamp_uses (t h : Bool) (e : Ed) :
    (∑ j, mark (e ∈ play t h j)) = times t * mark (active h e) := by
  rw [mark_sum]
  have he : mark (active h e) = if active h e then 1 else 0 := by
    by_cases ha : active h e <;> simp [ha]
  rw [he]
  clear he
  revert t h e
  decide +kernel

set_option maxHeartbeats 800000 in
theorem matching (t h : Bool) (j : Fin (len t h)) (r : Role) :
    (∑ e, mark (r ∈ ends e ∧ e ∈ play t h j)) ≤ 1 := by
  rw [mark_sum]
  revert t h j r
  decide +kernel

theorem playing_full (h : Bool) (j : Fin (len true h)) :
    useNode true h j = true ∧
    ∀ r, (∑ e, mark (r ∈ ends e ∧ e ∈ play true h j)) = 1 := by
  cases h
  · exact ⟨decide_eq_true j.isLt,fun r => covers r 0⟩
  · exact ⟨decide_eq_true j.isLt,fun r => covers r j⟩

variable {q d m D p : ℕ} (a : Addr q d m) [NeZero d] (h : Fin q → Bool)

abbrev Round (t : Bool) := Σ i, Fin (len t (h i))

def roundRow (t : Bool) (r : Round h t) :=
  planting a r.1 (useNode t (h r.1) r.2) (fun e => e ∈ play t (h r.1) r.2)

theorem rounds (t : Bool) (r : Round h t) : feasible a (roundRow a h t r) :=
  planting_ok _ _ _ _ (matching t (h r.1) r.2)

theorem total (t : Bool) (e : Atom a) :
    (∑ r, roundRow a h t r e) = times t * weight a h e := by
  rw [Fintype.sum_sigma]
  rcases e with n | l
  · simp only [roundRow,planting,← mul_sum,uses,weight]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_; ring
  · simp only [roundRow,planting,mark_and,← mul_sum,lamp_uses,weight]
    rw [sum_eq_single_of_mem l.1.1 (mem_univ _)]
    · simp
    · intro i _ hi
      rw [mark_not (Ne.symm hi),zero_mul]

omit [NeZero d] in
theorem doubles (hu : (∑ i, units (h i)) = D) : Fintype.card (Round h true) = 2 * D := by
  rw [Fintype.card_sigma]
  have hlen (i : Fin q) : len true (h i) = 2 * units (h i) := rfl
  simp only [Fintype.card_fin,hlen,← mul_sum,hu]

theorem cover (hu : (∑ i, units (h i)) = D) : DoubleCover (system a h) D :=
  (double_iff (uniform a h)).mpr (color_from_rows a h (roundRow a h true)
    (rounds a h true) (total a h true) (doubles h hu))

theorem color (hu : (∑ i, units (h i)) = D) (hp : (∑ i, (h i).toNat) = p) :
    HasProperEdgeColoring (system a h) (D + p) := by
  apply rep_one.mp
  refine color_from_rows a h (roundRow a h false) (rounds a h false) (total a h false) ?_
  rw [Fintype.card_sigma]
  have hlen (i : Fin q) : len false (h i) = units (h i) + (h i).toNat := rfl
  simp only [Fintype.card_fin,hlen,sum_add_distrib,hu,hp]

theorem site_degree (hu : (∑ i, units (h i)) = D) (s : Site d m) :
    load a (weight a h) (.inl s) = D := by
  have one (r : Round h true) : load a (roundRow a h true r) (.inl s) = 1 := by
    unfold roundRow
    have hh := playing_full (h r.1) r.2
    rw [hh.1]
    exact saturated_site a r.1 _ hh.2 s
  have ht := sum_congr (rfl : (univ : Finset (Round h true)) = univ) fun r _ => one r
  rw [sum_const,smul_eq_mul,card_univ,doubles h hu,mul_one] at ht
  unfold load at ht ⊢
  rw [sum_comm] at ht
  have distribute (P : Prop) (k : ℕ) : mark P * (2 * k) = 2 * (mark P * k) :=
    mul_left_comm _ _ _
  simp only [← mul_sum,total,show times true = 2 by rfl,distribute] at ht
  omega

def blank (d m : ℕ) : N d m :=
  readNode (.inr ((fun _ _ => 1),0))

theorem full_node (hu : (∑ i, units (h i)) = D) :
    weight a h (.inl (blank d m)) = D := by
  let x : End d m := ((fun _ _ => 1),0)
  have hfree (i) : ¬ free a x.1 i := by
    intro hf
    have he := hf (lastDigit d)
    simp [x] at he
  change (∑ i, units (h i) * onNode a i (readNode (.inr x))) = D
  simp only [end_value,hfree,not_false_eq_true,mark_true,mul_one,hu]

def marked := (univ.image (nodeSupp a)) ∩ univ.image (system a h).support

theorem marked_size : (marked a h).card ≤ Fintype.card (N d m) :=
  (card_le_card inter_subset_left).trans (card_image_le.trans_eq card_univ)

theorem marked_star (v : Vert a) : ((marked a h).filter (fun S => v ∈ S)).card ≤ 4 := by
  apply le_trans _ ((show ((nStar a v).image (nodeSupp a)).card ≤ _ from card_image_le).trans
    (star_bound a v))
  refine card_le_card fun S hs => ?_
  obtain ⟨hm,hv⟩ := mem_filter.mp hs
  obtain ⟨n,_,rfl⟩ := mem_image.mp (mem_inter.mp hm).1
  exact mem_image.mpr ⟨n,(node_mem _ _ _).mp hv,rfl⟩

theorem full_support (hd : 0 < D) (hu : (∑ i, units (h i)) = D) :
    ∃ e, (system a h).support e ∈ marked a h ∧ supportMultiplicity (system a h) e = D := by
  let e : Jobs a h := ⟨.inl (blank d m),⟨0,by rw [full_node a h hu]; exact hd⟩⟩
  exact ⟨e,mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ (blank d m)),mem_image_of_mem _ (mem_univ e)⟩,
    (block_mult (support_inj a) _ e).trans (full_node a h hu)⟩

theorem maximum (hu : (∑ i, units (h i)) = D) : HasMaxDegree (system a h) D := by
  let s : Site d m := .inr (.inr ((fun _ _ => 1),0))
  refine ⟨cover_max (cover a h hu),.inl s,?_⟩
  rw [system,block_degree]; exact site_degree a h hu s

theorem unmarked (e : Jobs a h) (he : (system a h).support e ∉ marked a h) :
    ∃ l : Lamp a, e.1 = .inr l ∧ (system a h).support e = lightSupp a l := by
  rcases e with ⟨n|l,j⟩
  · exact (he (mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ n),
      mem_image_of_mem _ (mem_univ (⟨.inl n,j⟩ : Jobs a h))⟩)).elim
  · exact ⟨l,rfl,rfl⟩

def hue : Role → Fin 3 := ![0,1,0,1,2,1,0,2,2,1]
theorem proper_hue : ∀ e, hue (petersenEdges e).1 ≠ hue (petersenEdges e).2 := by decide

def part : Vert a → Fin 3
  | .inl (.inr (.inr x)) => hue x.2
  | .inr (.inr l) => Replacement.missing (hue (low a l).2) (hue (high a l).2)
  | _ => 0

theorem light_trip : ∃ π : Vert a → Fin 3, ∀ e, (system a h).support e ∉ marked a h →
    ∀ j, ∃! v, v ∈ (system a h).support e ∧ π v = j := by
  refine ⟨part a,fun e he j => ?_⟩
  obtain ⟨l,_,hl⟩ := unmarked a h e he
  rw [hl]
  exact Replacement.rainbow (part a) (ep a (low a l)) (ep a (high a l)) (extra a l)
    (proper_hue l.2) rfl j

theorem light_linear (e f : Jobs a h) (he : (system a h).support e ∉ marked a h)
    (hf : (system a h).support f ∉ marked a h) (hn : e ≠ f) :
    ((system a h).support e ∩ (system a h).support f).card ≤ 1 := by
  obtain ⟨l,hel,hsl⟩ := unmarked a h e he
  obtain ⟨t,hft,hst⟩ := unmarked a h f hf
  have hne : l ≠ t := by
    rintro rfl
    have h₁ : e.1 = f.1 := hel.trans hft.symm
    have hh : weight a h e.1 ≤ 1 := by rw [hel,weight]; exact mark_le _
    rcases e with ⟨i,x⟩
    rcases f with ⟨j,y⟩
    change i = j at h₁
    subst j
    have hxy : x = y := Fin.ext (by change weight a h i ≤ 1 at hh; omega)
    exact hn (by rw [hxy])
  rw [hsl,hst]
  have one (x : Vert a) (hx : x ∈ lightSupp a l ∩ lightSupp a t) :
      (x = ep a (low a l) ∧ hits a (low a l) t) ∨
      (x = ep a (high a l) ∧ hits a (high a l) t) := by
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    simp only [lightSupp,mem_insert,mem_singleton] at h₁
    rcases h₁ with rfl | rfl | rfl
    · exact Or.inl ⟨rfl,(ep_mem _ _ _).mp h₂⟩
    · exact Or.inr ⟨rfl,(ep_mem _ _ _).mp h₂⟩
    · exact (hne ((extra_mem _ _ _).mp h₂)).elim
  apply card_le_one.mpr
  intro x hx y hy
  rcases one x hx with ⟨rfl,h₁⟩ | ⟨rfl,h₁⟩ <;>
    rcases one y hy with ⟨rfl,h₂⟩ | ⟨rfl,h₂⟩
  · rfl
  · exact (hne (unique_lamp a l t h₁ h₂)).elim
  · exact (hne (unique_lamp a l t h₂ h₁)).elim
  · rfl

end KahnDisproof.Digit
