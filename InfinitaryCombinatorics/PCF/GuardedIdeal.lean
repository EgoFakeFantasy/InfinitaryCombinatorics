import InfinitaryCombinatorics.PCF.JointCutReaders

/-!
# Adjoining exactly one common guard to a threshold ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X : Type u} {J L K U : Ideal X}
  {a b : X → Cardinal.{u}} {τ μ : Cardinal.{u}}

/-- The least ideal containing both J (the excluded observations) and L
(the intrinsic small sets). Explicit exceptional sets are retained. -/
def guardedIdeal (J L : Ideal X) : Ideal X where
  Small S := ∃ Z : X → Prop, J.Small Z ∧ L.Small fun x => S x ∧ ¬ Z x
  empty_small := ⟨_,J.empty_small,L.subset_small L.empty_small fun _ h => h.1⟩
  subset_small := by
    rintro S T ⟨Z,hZ,hS⟩ h
    exact ⟨Z,hZ,L.subset_small hS fun _ ht => ⟨h _ ht.1,ht.2⟩⟩
  union_small := by
    rintro S T ⟨Z,hZ,hS⟩ ⟨W,hW,hT⟩
    refine ⟨_,J.union_small hZ hW,L.subset_small (L.union_small hS hT) ?_⟩
    rintro x ⟨h|h,hn⟩
    · exact Or.inl ⟨h,fun hz => hn (Or.inl hz)⟩
    exact Or.inr ⟨h,fun hw => hn (Or.inr hw)⟩

theorem guardedIdeal_le : (guardedIdeal J L).Le U ↔ J.Le U ∧ L.Le U := by
  constructor
  · intro h
    refine ⟨fun S hS => h S ⟨S,hS,?_⟩,fun S hS => h S ⟨_,J.empty_small,?_⟩⟩
    · exact L.subset_small L.empty_small fun _ hx => hx.2 hx.1
    exact L.subset_small hS fun _ hx => hx.1
  rintro ⟨hj,hl⟩ S ⟨Z,hZ,hS⟩
  apply U.subset_small (U.union_small (hj _ hZ) (hl _ hS))
  intro x hx
  exact or_iff_not_imp_left.mpr fun hn => ⟨hx,hn⟩

end InfinitaryCombinatorics.PCF
