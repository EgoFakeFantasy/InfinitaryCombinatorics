import InfinitaryCombinatorics.PCF.SpectralRankTests
import InfinitaryCombinatorics.PCF.SpectralIdeal

/-!
# Full nesting by reducing local column excess

Pull back tests and auxiliary generators to a tail before constructing
their common responses. Thus the input only needs progressivity on the
raw factors, with no additional gap above the index size.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X D : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : D → Cardinal.{u}} {δ θ : Cardinal.{u}} {G : X → Set I} {T : D → Set I}

/-- Restriction to a subproduct and discarding or relabelling some
inner rows cannot increase the exceptional charge. -/
theorem spectralExcess.comap {J : Type u}
    (hr : ∀ i, (a i).IsRegular) (p : J → I) (hp : ∀ i, #J < a (p i))
    (q : D → X) (inj : Function.Injective q)
    {S : Set I} (cost : (belowIdeal a θ).Small (· ∈ (spectralExcess a b G S))) :
    (belowIdeal (a ∘ p) θ).Small
      (· ∈ (spectralExcess (a ∘ p) (b ∘ q) (fun x => p ⁻¹' G (q x)) (p ⁻¹' S))) := by
  apply (below_image_iff p hr hp _).mp
  apply (belowIdeal a θ).subset_small cost
  rintro _ ⟨i,hi,rfl⟩
  refine ⟨hi.1,hi.2.trans ?_⟩
  let C := spectralColumn (a ∘ p) (b ∘ q) (fun x => p ⁻¹' G (q x)) (p ⁻¹' S) i
  have step (x : C) : q x.val ∈ spectralColumn a b G S (p i) := by
    refine ⟨?_,x.property.2⟩
    exact ((onSupport_image_local p hr (p ⁻¹' S)
      (fun j _ => (mk_set_le _).trans_lt (hp j))).mpr x.property.1).mono
        (image_preimage_subset _ _)
  exact mk_le_of_injective (f := fun x : C =>
    (⟨q x.val,step x⟩ : spectralColumn a b G S (p i))) fun _ _ h =>
      Subtype.ext (inj (congrArg Subtype.val h))

/-- The test generator and the inner generator at a label can be different.
No closure or unsplitness hypothesis is imposed on either input table. -/
theorem SeparatedRanks.system_of_excess (sep : SeparatedRanks b)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (inj : Function.Injective b) (hall : ∀ ν, Possible a ν → ν ∈ range b)
    (hg : ∀ x, Generates a (b x) (G x))
    {W : X → Set I} (ht : ∀ x, Generates a (b x) (W x))
    (cost : ∀ x, (belowIdeal a (Order.succ (b x))).Small (· ∈ (spectralExcess a b G (W x)))) :
    HasSpectralSystem a := by
  classical
  rcases finite_or_infinite I with hf | hinf
  · exact spectral_full hr hp ((Set.finite_range a).inter_of_left _)
  by_contra bad
  obtain ⟨U,hu,he⟩ := exists_ultrafilterDual_ideal_extending _
    ((spectralIdeal_proper_iff hr hp).mpr bad)
  let δ := Order.succ #I
  let S := {i | δ < a i}
  let c (i : S) := a i.val
  have hi : #S < δ := (mk_set_le S).trans_lt (Order.lt_succ _)
  have hc (i : S) : δ < c i := i.property
  have hr' (i : S) : (c i).IsRegular := hr _
  have hp' (i : S) : #S < c i := hi.trans (hc i)
  have good : HasSpectralSystem c := by
    let Y := {x | Possible c (b x)}
    let d (x : Y) := b x.val
    have all (ν) (h : Possible c ν) : ν ∈ range d := by
      have p : Possible a ν := possible_of_possible hr
        (fun i => (mk_set_le S).trans_lt (hp i))
        (fun i : S => possible_coordinate a hr i.val) h
      obtain ⟨x,rfl⟩ := hall ν p
      exact ⟨⟨x,h⟩,rfl⟩
    have short : SeparatedRanks d := by
      intro θ h
      obtain ⟨ρ,lo,cap⟩ := sep θ h
      exact ⟨ρ,lo,fun x => cap x.val⟩
    have ok (x : Y) : Possible c (d x) := x.property
    obtain ⟨B,gen,bound⟩ := short.tests hr' (isRegular_succ (aleph0_le_mk I)) hi hc
      (inj.comp Subtype.val_injective) ok
      (fun x => (ht x.val).comap Subtype.val hr hp')
      (fun x : Y => (hg x.val).comap Subtype.val hr hp')
      (fun x => spectralExcess.comap hr Subtype.val hp'
        (Subtype.val : Y → X) Subtype.val_injective (cost x.val))
    have hB : SpectralExpansionBound c d B := by
      intro θ h
      obtain ⟨x,rfl⟩ := all _ h
      exact bound x
    choose t ht using fun x : {ν // Possible c ν} => all x.val x.property
    have h : (d ∘ t) = fun x => x.val := funext ht
    exact ⟨_,h ▸ (hB.system hr' hp' all gen).reindex id t hr' hp'⟩
  apply hu.isProper
  apply U.subset_small (U.union_small (he (· ∈ S) good) (spectralIdeal_light hr hp he δ))
  exact fun i _ => ((Order.succ_le_of_lt (hp i)).lt_or_eq.imp id Eq.symm)

end InfinitaryCombinatorics.PCF
