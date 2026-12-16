import InfinitaryCombinatorics.PCF.SpectralLocalTransfer
import InfinitaryCombinatorics.PCF.SpectralIdeal

/-!
# Full spectral nesting from locally bounded column load
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {G : X → Set I}

/-- No room between the index size and the least regular is required.
The original family is auxiliary; the output is a single nested family
indexed by the entire actual spectrum. -/
theorem LightIncidence.system (sp : LightIncidence a G)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hall : ∀ ν, Possible a ν → ν ∈ range b)
    (hg : ∀ x, Generates a (b x) (G x)) : HasSpectralSystem a := by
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
    let A (x : Y) : Set S := Subtype.val ⁻¹' G x.val
    have inc : LightIncidence c A := by
      intro i
      exact (mk_le_of_injective
        (f := fun x : {x // i ∈ A x} => (⟨x.val.val,x.property⟩ : {x // i.val ∈ G x}))
        (fun _ _ h => by
          have hv := congrArg Subtype.val h
          exact Subtype.ext (Subtype.ext hv))).trans_lt (sp i.val)
    have all (ν) (h : Possible c ν) : ν ∈ range d := by
      have p : Possible a ν := possible_of_possible hr
        (fun i => (mk_set_le S).trans_lt (hp i))
        (fun i : S => possible_coordinate a hr i.val) h
      obtain ⟨x,rfl⟩ := hall ν p
      exact ⟨⟨x,h⟩,rfl⟩
    have ok (x : Y) : Possible c (d x) := x.property
    have gen (x : Y) : Generates c (d x) (A x) :=
      (hg x.val).comap Subtype.val hr hp'
    obtain ⟨B,hB⟩ := (spectralSystem_iff_transfer hr' hp' ok all).mpr
      (inc.transfer hr' (isRegular_succ (aleph0_le_mk I)) hi hc ok all gen)
    choose t ht using fun x : {ν // Possible c ν} => all x.val x.property
    have h : (d ∘ t) = fun x => x.val := funext ht
    exact ⟨_,h ▸ hB.reindex id t hr' hp'⟩
  apply hu.isProper
  apply U.subset_small (U.union_small (he (· ∈ S) good) (spectralIdeal_light hr hp he δ))
  exact fun i _ => ((Order.succ_le_of_lt (hp i)).lt_or_eq.imp id Eq.symm)

end InfinitaryCombinatorics.PCF
