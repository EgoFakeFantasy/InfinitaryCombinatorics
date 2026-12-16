import InfinitaryCombinatorics.PCF.SpectralLocalLoad

/-!
# Local labels suffice for full spectral nesting

The size of each test after removing the auxiliary list is paid for
by a prefix bound for that test's own cofinality.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X D : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : D → Cardinal.{u}} {δ θ : Cardinal.{u}} {G : X → Set I} {T : D → Set I}

/-- Relative to a common list Λ, a test has affordable residual width
if the prefix at its residual width has no larger possible cofinality. -/
def AffordableTest (a : I → Cardinal.{u}) (Λ : Set Cardinal.{u})
    (ν : Cardinal.{u}) : Prop :=
  ∃ S χ, Generates a ν S ∧ #(freshSpectrum a Λ S) ≤ lift.{u+1} χ ∧
    (belowIdeal a (Order.succ ν)).Small (· ∈ {i | a i ≤ χ})

/-- No assumptions on the size or progressivity of the whole spectrum. -/
theorem LightBook.system_of_tests {Λ : Set Cardinal.{u}} (book : LightBook a Λ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : ∀ θ, θ.IsRegular → ∃ ρ < θ, ∀ ν, Possible a ν → ν < θ → ν ≤ ρ)
    (localCost : ∀ ν, Possible a ν → AffordableTest a Λ ν) :
    HasSpectralSystem a := by
  classical
  rcases isEmpty_or_nonempty I with h | h
  · exact spectral_full hr hp ((Set.finite_range a).inter_of_left _)
  obtain ⟨k,_,hk,_⟩ := progressive_enumeration hr hp
  choose t ht using fun x : {ν // Possible a ν} => (hk _).mp x.property
  let X := range t
  let b (x : X) := k x.val
  have inj : Function.Injective b := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ e
    have eq : x = y := Subtype.ext ((ht x).symm.trans (e.trans (ht y)))
    exact Subtype.ext (congrArg t eq)
  have all (ν) (h : Possible a ν) : ν ∈ range b :=
    ⟨⟨t ⟨ν,h⟩,mem_range_self _⟩,ht _⟩
  have hb (x : X) : Possible a (b x) := (hk _).mpr (mem_range_self x.val)
  have sp : SeparatedRanks b := by
    intro θ hθ
    obtain ⟨ρ,hρ,cap⟩ := sep θ hθ
    exact ⟨ρ,hρ,fun x => cap _ (hb x)⟩
  obtain ⟨G,hg,low⟩ := book.rows hr hp inj hb
  choose T χ ht size cut using fun x => localCost _ (hb x)
  exact sp.system_of_excess hr hp inj all hg ht fun x =>
    (belowIdeal a _).subset_small (cut x) (spectralExcess.prefix hr inj low (size x))

end InfinitaryCombinatorics.PCF
