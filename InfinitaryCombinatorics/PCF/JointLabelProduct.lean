import InfinitaryCombinatorics.PCF.SizedJointLimit

/-!
# Reading the individual label products of the common law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A X L J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ : Cardinal.{u}} {S : L → Set X} {V : J → X → Ideal A}
  {T : J → Set A} {τ : J → Cardinal.{u}}
/-- Reverse direction for an existing flattened true cofinality:
the intermediate factor values are read at exactly the same outer law. -/
theorem labels_of_fubini_value {D : Ideal X} {W : X → Ideal A}
    {b : X → Cardinal.{u}} {ν : Cardinal.{u}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #X < a i)
    (hu : ∀ x, (W x).IsUltrafilterDual)
    (ht : ∀ x, HasTrueCofinality (frame a (W x)) (length (b x)))
    (hD : D.IsUltrafilterDual)
    (hc : HasTrueCofinality (frame a (D.fubini W)) (length ν)) :
    HasTrueCofinality (frame b D) (length ν) := by
  have hb (x) : (b x).IsRegular := by
    obtain ⟨μ,hμ,hm⟩ := ultra_tcf_indexed hr (hu x)
    exact unique_tcf _ hm (ht x) ▸ hμ
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed hb hD
  exact unique_tcf _ (fubini_tcf hr hp W hu ht hD hρ) hc ▸ hρ

end InfinitaryCombinatorics.PCF
