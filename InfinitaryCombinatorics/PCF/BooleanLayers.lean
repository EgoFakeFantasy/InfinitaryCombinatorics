import InfinitaryCombinatorics.PCF.UniformDensity
import InfinitaryCombinatorics.PCF.RankedLinks

/-!
# Linking Boolean layers

A set-sized form of Abraham–Magidor, Cardinal Arithmetic, Corollary
8.27. The subalgebras need not contain every infimum in the ambient
algebra. We only use binary meets, complements and the trace bases.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set Forcing
universe u
variable {B I : Type u} {μ θ σ : Cardinal.{u}}

section Linked
variable [BooleanAlgebra B] {D S : Set B}

/-- A partition of the positive part of D into at most μ linked sets.
The colouring outside the positive part is irrelevant. -/
def LinkedOn (D : Set B) (μ : Cardinal.{u}) : Prop :=
  ∃ c : B → Point μ, ∀ x ∈ D, x ≠ ⊥ → ∀ y ∈ D, y ≠ ⊥ → c x = c y → x ⊓ y ≠ ⊥

theorem LinkedOn.mono (hd : LinkedOn D μ) (h : S ⊆ D) : LinkedOn S μ := by
  obtain ⟨c,hc⟩ := hd
  exact ⟨c,fun x hx hnx y hy => hc x (h hx) hnx y (h hy)⟩

theorem linked_of_colour (hm : ℵ₀ ≤ μ) (c : {x : B // x ∈ D ∧ x ≠ ⊥} → Point μ)
    (hc : ∀ x y, c x = c y → x.val ⊓ y.val ≠ ⊥) : LinkedOn D μ := by
  obtain ⟨d⟩ : Nonempty (Point μ) := mk_ne_zero_iff.mp
    (by rw [mk_ord_toType]; exact (aleph0_pos.trans_le hm).ne')
  let f := Function.extend Subtype.val c (fun _ => d)
  have hf (x) (hx : x ∈ D) (hn : x ≠ ⊥) : f x = c ⟨x,hx,hn⟩ :=
    Subtype.val_injective.extend_apply c _ ⟨x,hx,hn⟩
  refine ⟨f,fun x hx hnx y hy hny hxy => ?_⟩
  exact hc ⟨x,hx,hnx⟩ ⟨y,hy,hny⟩ ((hf _ hx hnx).symm.trans (hxy.trans (hf _ hy hny)))

theorem linked_small (hm : ℵ₀ ≤ μ) (h : #D ≤ μ) : LinkedOn D μ := by
  obtain ⟨e⟩ : Nonempty (D ↪ Point μ) := h.trans_eq (mk_ord_toType _).symm
  refine linked_of_colour hm (fun x => e ⟨x.val,x.property.1⟩) (fun x y hxy => ?_)
  have he : x.val = y.val := congrArg (Subtype.val : D → B) (e.injective hxy)
  rw [he,inf_idem]
  exact y.property.2

theorem LinkedOn.iUnion (hm : ℵ₀ ≤ μ) (hi : #I ≤ μ) {F : I → Set B}
    (h : ∀ i, LinkedOn (F i) μ) : LinkedOn (⋃ i, F i) μ := by
  choose c hc using h
  let V := {x : B // x ∈ ⋃ i, F i ∧ x ≠ ⊥}
  choose t ht using fun x : V => mem_iUnion.mp x.property.1
  have hsize : #(I × Point μ) ≤ #(Point μ) := by
    rw [mk_prod,lift_id,lift_id,mk_ord_toType]
    exact (mul_le_mul' hi le_rfl).trans_eq (mul_eq_self hm)
  obtain ⟨e⟩ := hsize
  refine linked_of_colour hm (fun x => e (t x,c (t x) x.val)) (fun x y hxy => ?_)
  obtain ⟨he,hc'⟩ := Prod.mk.inj (e.injective hxy)
  rw [he] at hc'
  exact hc _ _ (he ▸ ht x) x.property.2 _ (ht y) y.property.2 hc'

end Linked

variable [CompleteBooleanAlgebra B] [LinearOrder I] [WellFoundedLT I] {F : I → Set B}

/-- At stage i the small bases must work on the union of all
strictly earlier layers. The layers themselves may overlap. -/
theorem linked_layers (ht : ℵ₀ ≤ θ) (hm : ℵ₀ ≤ μ) (he : μ ^ θ = μ) (hi : #I ≤ 2 ^ μ)
    (hF : Monotone F) (hf : ∀ i, BoolStage (F i)) (hc : ∀ i, LinkedOn (F i) μ)
    (hb : ∀ i, TraceBasis (⋃ j : Iio i, F j.val) θ) : LinkedOn (⋃ i, F i) μ := by
  let X := {x : B // x ∈ ⋃ i, F i ∧ x ≠ ⊥}
  choose r hr hmin using fun x : X => wellFounded_lt.has_min {i | x.val ∈ F i}
    (mem_iUnion.mp x.property.1)
  have rank (x : X) (i) (hx : x.val ∈ F i) : r x ≤ i := le_of_not_gt (hmin x i hx)
  have meet (x y : X) (h : x.val ⊓ y.val ≠ ⊥) :
      ∃ z : X, z ≤ x ∧ z ≤ y ∧ r z ≤ max (r x) (r y) := by
    have hm := (hf (max (r x) (r y)) _ (hF (le_max_left _ _) (hr x))
      _ (hF (le_max_right _ _) (hr y))).1
    exact ⟨⟨_,mem_iUnion.mpr ⟨_,hm⟩,h⟩,inf_le_left,inf_le_right,rank _ _ hm⟩
  have pos (x y : X) (h : Compatible x y) : x.val ⊓ y.val ≠ ⊥ := by
    obtain ⟨z,hz,hz'⟩ := h
    exact fun h => z.property.2 (bot_unique ((le_inf (show z.val ≤ x.val from hz)
      (show z.val ≤ y.val from hz')).trans_eq h))
  have screens (x y : X) : ∃ P : Set X, #P ≤ θ ∧ Screen r x (r y) P := by
    let E := ⋃ j : Iio (r y), F j.val
    obtain ⟨U,hu,hU,hx,hgen⟩ := hb (r y) x.val
    let P := (Subtype.val : X → B) ⁻¹' U
    have hp : #P ≤ θ := (mk_image_eq Subtype.val_injective (s := P)).symm.trans_le
      ((mk_le_mk_of_subset (image_preimage_subset _ _)).trans hu)
    refine ⟨P,hp,fun z hlt hn => ?_⟩
    have hd : x.val ⊓ z.val = ⊥ := by
      by_contra h
      obtain ⟨v,hv,hv',_⟩ := meet x z h
      exact hn ⟨v,hv,hv'⟩
    have hzc : z.valᶜ ∈ E := mem_iUnion.mpr
      ⟨⟨_,hlt⟩,(hf _ _ (hr z) _ (hr z)).2⟩
    obtain ⟨a,ha,haz⟩ := hgen _ hzc (by
      rw [← disjoint_compl_right_iff,compl_compl]
      exact disjoint_iff.mpr hd)
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hU ha)
    have hnz : a ≠ ⊥ := fun h => x.property.2 (bot_unique ((hx _ ha).trans_eq h))
    let v : X := ⟨a,mem_iUnion.mpr ⟨_,hj⟩,hnz⟩
    refine ⟨v,ha,hx _ ha,(rank v _ hj).trans_lt j.property,fun h => pos v z h ?_⟩
    exact disjoint_iff.mp (disjoint_compl_left.mono haz le_rfl)
  choose p hp using hc
  obtain ⟨c,hc'⟩ := ranked_links ht hm he hi screens (fun x y h => meet x y (pos x y h))
    (fun x => p (r x) x.val) (by
      intro x y hxy h
      change p (r x) x.val = p (r y) y.val at h
      rw [hxy] at h
      obtain ⟨z,hz,hz',_⟩ := meet x y
        (hp _ _ (hxy ▸ hr x) x.property.2 _ (hr y) y.property.2 h)
      exact ⟨z,hz,hz'⟩)
  exact linked_of_colour hm c (fun x y h => pos x y (hc' _ _ h))

theorem linked_rich_layers (hs : ℵ₀ ≤ σ) (hm : ℵ₀ ≤ μ) (he : μ ^ θ = μ)
    (ht : σ ≤ θ) (hp : ∀ κ < σ, 2 ^ κ ≤ θ) (hi : #I ≤ 2 ^ μ) (hcc : ChainCondition σ B)
    (hF : Monotone F) (hf : ∀ i, BoolStage (F i)) (hc : ∀ i, LinkedOn (F i) μ)
    (hd : ∀ i, MeetRich (F i) σ) : LinkedOn (⋃ i, F i) μ := by
  apply linked_layers (hs.trans ht) hm he hi hF hf hc
  intro i
  exact trace_of_chain (F := fun j : Iio i => F j.val)
    (fun _ _ h => hF h) (fun j => hd j.val) hcc hs ht hp

end InfinitaryCombinatorics.PCF
