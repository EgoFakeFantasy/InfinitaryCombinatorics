import InfinitaryCombinatorics.Forcing.Boolean.Formula
import InfinitaryCombinatorics.Forcing.Boolean.Ground

/-! Coverage is a bounded formula of pure set theory, evaluated using
unrestricted quantifiers in the full hierarchy of names. -/

noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {B I J : Type u} [CompleteBooleanAlgebra B]

/-- Slots 0 and 1 name the candidate set and the family of responses.
The body reads ∀ i ∈ candidates, ∃ t ∈ responses, i ∈ t. -/
def cover : Formula 1 2 :=
  .forallE (.imp (.mem (.bound 0) (.bound 1))
    (.existsE (.conj (.mem (.bound 0) (.bound 3)) (.mem (.bound 1) (.bound 0)))))

def args (a w : Name B) : Assignment B 2 :=
  ⟨Fin.cases a (fun _ => w), fun _ => a⟩

def family (f : I → Name B) : Name B := .mk I f (fun _ => ⊤)

theorem mem_family (x : Name B) (f : I → Name B) :
    Name.mem x (family f) = ⨆ i, Name.eqv x (f i) := by
  simp only [Name.mem, family, Name.idx, Name.child, Name.weight, top_inf_eq]

theorem member_union (x : Name B) (f : J → Name B) :
    (⨆ t, Name.mem t (family f) ⊓ Name.mem x t) = ⨆ j, Name.mem x (f j) := by
  apply le_antisymm
  · refine iSup_le fun t => ?_
    rw [mem_family, iSup_inf_eq]
    exact iSup_le fun j => le_iSup_of_le j (Name.mem_right _ _ _)
  · refine iSup_le fun j => le_iSup_of_le (f j) (le_inf ?_ le_rfl)
    rw [mem_family]
    exact le_iSup_of_le j (by simp)

/-- Both inclusions quantify over arbitrary names, even those that are
mixtures of many ground tags. -/
theorem cover_family (f : I → Name B) (g : J → Name B) :
    value (args (family f) (family g)) cover = ⨅ i, ⨆ j, Name.mem (f i) (g j) := by
  change (⨅ x, Name.mem x (family f) ⇨
    ⨆ t, Name.mem t (family g) ⊓ Name.mem x t) = _
  simp_rw [member_union, mem_family]
  apply le_antisymm
  · refine le_iInf fun i => (iInf_le _ (f i)).trans ?_
    have top : (⨆ k, Name.eqv (f i) (f k)) = ⊤ :=
      top_unique (le_iSup_of_le i (by simp))
    rw [top, top_himp]
  · refine le_iInf fun x => le_himp_iff.mpr ?_
    rw [inf_iSup_eq]
    refine iSup_le fun i => (inf_le_inf_right _ (iInf_le _ i)).trans ?_
    rw [iSup_inf_eq]
    exact iSup_le fun j => le_iSup_of_le j (by rw [inf_comm]; exact Name.mem_left _ _ _)

def coverArgs (v : J → I → B) : Assignment B 2 :=
  args (family (Name.tag (I := I))) (family fun j => Name.subset (v j))

theorem cover_value (v : J → I → B) :
    value (coverArgs v) cover = ⨅ i, ⨆ j, v j i := by
  simp only [coverArgs, cover_family, Name.mem_subset]

end InfinitaryCombinatorics.Forcing.Boolean
