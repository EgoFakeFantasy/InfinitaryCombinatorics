import InfinitaryCombinatorics.PCF.ClubReservoirSupply

/-!
# Pull back a prescribed marginal along a family of ultrafilters
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

/-- Impose all large-set requirements of the target before choosing the
outer ultrafilter. No width restriction is needed for this part. -/
def sumDemand {I Z : Type u} (L : Ideal I) (F : I → Ideal Z)
    (V : Ideal Z) : Ideal I where
  Small A := ∃ S, V.Eventually S ∧ L.Small fun i => A i ∧ (F i).Eventually S
  empty_small := ⟨fun _ => True,V.eventually_of_forall fun _ => trivial,
    L.subset_small L.empty_small fun _ h => h.1⟩
  subset_small := by
    rintro A B ⟨S,hS,h⟩ hsub
    exact ⟨S,hS,L.subset_small h fun i hi => ⟨hsub i hi.1,hi.2⟩⟩
  union_small := by
    rintro A B ⟨S,hS,hs⟩ ⟨T,hT,ht⟩
    refine ⟨_,V.eventually_and hS hT,L.subset_small (L.union_small hs ht) ?_⟩
    rintro i ⟨(hi|hi),hw⟩
    · exact Or.inl ⟨hi,(F i).eventually_mono hw fun _ hp => hp.1⟩
    exact Or.inr ⟨hi,(F i).eventually_mono hw fun _ hp => hp.2⟩

theorem sumDemand.above {I Z : Type u} (L : Ideal I) (F : I → Ideal Z)
    (V : Ideal Z) : L.Le (sumDemand L F V) := by
  intro A h
  exact ⟨fun _ => True,V.eventually_of_forall fun _ => trivial,
    L.subset_small h fun _ hi => hi.1⟩

end InfinitaryCombinatorics.PCF
