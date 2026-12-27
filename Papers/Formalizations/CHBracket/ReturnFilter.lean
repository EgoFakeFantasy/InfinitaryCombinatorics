import Formalizations.CHBracket.SequenceTrace

/-!
# From the critical embedding to a normal filter on the original model

Apply the internal trace result to the collapsed enumeration and
separate its selected values in the elementary submodel. The same
height and source work for the filter formulation.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace Part.Indexed
variable {V : World} {M : Part V} (s : M.Indexed κ)
variable (m : ModelMeasure M.W κ)
include s

theorem family_trace (c : M.W.omegaClosed) (A : Z) (a : A ∈ M.X) (e : indexedIn κ M.X A) :
    filteredPart m.large A ∈ M.X := by
  obtain ⟨f,g,rfl⟩ := e
  let T := subsetCode (m.selected (M.col ∘ f))
  have t := m.arbitraryTrace s.contains c (s.colGraph (f := f) g)
  have b := s.original (code_subset _) t
  have w := extract a b (show graphOn f ∈ M.X from g)
  suffices ZFSet.sep (fun y => ∃ i ∈ T, ZFSet.pair i y ∈ graphOn f) (ZFSet.range f) =
      filteredPart m.large (ZFSet.range f) from this ▸ w
  apply ZFSet.ext
  intro y
  unfold filteredPart
  rw [ZFSet.mem_sep,ZFSet.mem_sep]
  apply and_congr_right
  intro hy
  constructor
  · rintro ⟨z,hz,l⟩
    obtain ⟨i,rfl⟩ := entries.mp (code_subset _ hz)
    obtain ⟨B,u,d⟩ := mem_code.mp hz
    exact ⟨B,u,((s.image_code (s.values g i) B).mp d).trans (graphOn_iff.mp l)⟩
  rintro ⟨B,u,d⟩
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hy
  exact ⟨_,mem_code.mpr ⟨B,u,(s.image_code (s.values g i) B).mpr d⟩,graphOn_iff.mpr rfl⟩

theorem many (h : κ.IsInaccessible) (c : M.W.omegaClosed)
    (n : ℕ) (v : Fin n → Set (Stage κ)) (t : ∀ i, v i ∈ m.large) : #(⋂ i, v i) = κ := by
  let C := m.source s.contains c
  have p : ∀ᶠ j in C.U, ∀ i, j ∈ v i := C.countMeet h.aleph0_lt fun i =>
    (m.measure_iff (v i) (m.internal _ (t i))).mpr (t i)
  refine le_antisymm (mk_set_le _ |>.trans_eq (mk_ord_toType _)) (le_of_not_gt fun lt => ?_)
  obtain ⟨i,l⟩ := boundStage h.isRegular lt (fun j : ↥(⋂ i, v i) => j.val)
  obtain ⟨j,a,b⟩ := (p.and (C.high i)).exists
  exact b.not_ge (l ⟨j,mem_iInter.mpr a⟩).le

def normalFamily (h : κ.IsInaccessible) (c : M.closed) (a : m.Normal) :
    NormalFamily M.X κ where
  F := m.large
  many := s.many m h (s.omegaClosed h.aleph0_lt c)
  decides A b := m.ultra A (M.internal b (s.fixedK (code_subset _)))
  diagonal _ b t := a _ (s.series_fixed b) t
  amenable := s.family_trace m (s.omegaClosed h.aleph0_lt c)

end Part.Indexed

theorem OmegaOneRamsey.filter (h : OmegaOneRamsey κ) : OmegaOneRamseyFilter κ := by
  refine good_iff.mpr ⟨h.1,fun ρ => ?_⟩
  obtain ⟨θ,b,r,V,l,g⟩ := h.2 ρ
  refine ⟨θ,b,r,V,l,fun A a => ?_⟩
  obtain ⟨M,t,s,p,c,⟨J⟩⟩ := g A a
  exact ⟨M,t,s,p,c,⟨s.normalFamily (J.seed s).measure h.inaccessible c (J.seed s).normal⟩⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
