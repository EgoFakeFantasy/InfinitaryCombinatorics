import InfinitaryCombinatorics.InnerModel.Lists.Hulls.WindowClub

/-! # Reading a cut from a single window

Use the original parameters and the index of the window, replacing
the target ordinal by its intersection with that window. This reads
the full cut, including at repeated points of the nondecreasing range.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (e : Extensional M)
set_predicate WindowTrace / windowTrace_m (X G F s D p ξ l B) in M using e :=
  ⟪∀ y, y ∈ B ↔ y ∈ ξ ∧ ∃ j ∈ l, WindowRow(X,G,F,s,D,p,ξ,j,y)⟫

end

variable {X F G s D p q i j U V H K A B z : M.Domain}

variable {β ξ l y C : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

include Z in
theoremₛ WindowTrace.unique (r : WindowTrace (M := M) X G F s D p ξ l A)
    (t : WindowTrace (M := M) X G F s D p ξ l B) : A = B :=
  Z.1.eq_of_same_members _ _ fun y => (r y).trans (t y).symm

theoremₛ WindowRow.restrict (r : WindowRow (M := M) X G F s D p β l ξ)
    (jl : M.MemberSubset j l) :
    WindowRow (M := M) X G F s D p β j y ↔ WindowRow (M := M) X G F s D p ξ j y := by
  haveₛ⟨K,t,read⟩ := r
  refine exists_congr fun H => and_congr_right fun h => forall_congr' fun z => ?_
  have sub := h.mono t jl
  rw [read z]
  exact iff_congr Iff.rfl ⟨fun a => ⟨⟨a.1,sub _ a.2⟩,a.2⟩,fun a => ⟨a.1.1,a.2⟩⟩

include Z in
theoremₛ WindowRow.trace (r : WindowRow (M := M) X G F s D p β l ξ)
    (oi : M.IsOrdinal i) (li : M.mem l i)
    (read : ∀ y, M.mem y C ↔ ∃ j, M.mem j i ∧ WindowRow (M := M) X G F s D p β j y)
    (cut : ∀ y, M.mem y B ↔ M.mem y C ∧ M.mem y ξ) :
    WindowTrace (M := M) X G F s D p ξ l B := by
  intro y
  rw [cut y,read y]
  constructor
  · rintro ⟨⟨j,ji,t⟩,yx⟩
    have jl : M.mem j l := by
      rcases oi.compare_eq_l Z.1 ji li with eq | lt | gt
      · subst j
        exact (KP.mem_irrefl_d k y (t.unique Z r ▸ yx)).elim
      · exact lt
      · exact (KP.mem_irrefl_d k y (r.mono t ((oi.mem ji).transitive _ gt) _ yx)).elim
    exact ⟨yx,j,jl,(r.restrict ((oi.mem li).transitive _ jl)).mp t⟩
  rintro ⟨yx,j,jl,t⟩
  exact ⟨⟨j,oi.transitive _ li _ jl,(r.restrict ((oi.mem li).transitive _ jl)).mpr t⟩,yx⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
