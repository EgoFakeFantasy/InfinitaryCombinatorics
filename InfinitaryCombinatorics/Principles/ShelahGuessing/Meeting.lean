import InfinitaryCombinatorics.Principles.ShelahGuessing.Defs

/-! # Transport of small meeting families along injections -/

namespace InfinitaryCombinatorics.ShelahGuessing

open Set Cardinal
universe u
variable {X Y : Type u} {θ ρ : Cardinal.{u}}

/-- A witness on S may be used with a larger target, and with tables
of size *at most* ω. The original H predicate requires exact cardinalities. -/
structure Meets (θ : Cardinal.{u}) (S : Set X) (F : Set (Set X)) : Prop where
  shape : ∀ t ∈ F, t ⊆ S ∧ #t ≤ ℵ₀
  hit : ∀ A ⊆ S, θ ≤ #A → ∃ t ∈ F, ℵ₀ ≤ #(t ∩ A : Set X)

theorem meet_large {F : Set (Set X)}
    (h : ∀ A : Set X, #A = θ → ∃ t ∈ F, #(t ∩ A : Set X) = ℵ₀)
    {A : Set X} (ha : θ ≤ #A) : ∃ t ∈ F, ℵ₀ ≤ #(t ∩ A : Set X) := by
  obtain ⟨B,hb,he⟩ := le_mk_iff_exists_subset.mp ha
  obtain ⟨t,ht,hm⟩ := h B he
  exact ⟨t,ht,hm.ge.trans (mk_le_mk_of_subset (inter_subset_inter_right _ hb))⟩

/-- Restrict the preimage to the domain S and return it as a set in X. -/
def pull (S : Set X) (g : S → Y) (t : Set Y) : Set X :=
  Subtype.val '' (g ⁻¹' t)

theorem pull_subset (S : Set X) (g : S → Y) (t : Set Y) : pull S g t ⊆ S := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem pull_size (S : Set X) {g : S → Y} (hg : Function.Injective g) (t : Set Y) :
    #(pull S g t) ≤ #t :=
  mk_image_le.trans (mk_preimage_of_injective g t hg)

theorem H.on_set (h : H θ ρ) (S : Set X) (hs : #S ≤ ρ) :
    ∃ F : Set (Set X), #F ≤ ρ ∧ Meets θ S F := by
  obtain ⟨D,hd,ht,ha⟩ := h
  obtain ⟨g⟩ := (show Nonempty (S ↪ Point ρ) from hs.trans_eq (mk_ord_toType _).symm)
  refine ⟨pull S g '' D,mk_image_le.trans hd,?_,?_⟩
  · rintro _ ⟨t,hm,rfl⟩
    exact ⟨pull_subset S g t,(pull_size S g.injective t).trans_eq (ht t hm)⟩
  intro A hsub hbig
  let B := (Subtype.val : S → X) ⁻¹' A
  have hb : #B = #A := mk_preimage_of_injective_of_subset_range _ A
    Subtype.val_injective (fun x hx => ⟨⟨x,hsub hx⟩,rfl⟩)
  have he : #(g '' B) = #A := (mk_image_eq g.injective).trans hb
  obtain ⟨t,hm,hmeet⟩ := meet_large ha (hbig.trans_eq he.symm)
  let C := (g ⁻¹' t) ∩ B
  have hi : t ∩ (g '' B) ⊆ g '' C := by
    rintro _ ⟨hy,x,hx,rfl⟩
    exact ⟨x,⟨hy,hx⟩,rfl⟩
  have hj : Subtype.val '' C ⊆ pull S g t ∩ A := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx.1,rfl⟩,hx.2⟩
  have hc : ℵ₀ ≤ #C := hmeet.trans ((mk_le_mk_of_subset hi).trans mk_image_le)
  exact ⟨_,mem_image_of_mem _ hm,(hc.trans_eq (mk_image_eq Subtype.val_injective).symm).trans
    (mk_le_mk_of_subset hj)⟩

end InfinitaryCombinatorics.ShelahGuessing
