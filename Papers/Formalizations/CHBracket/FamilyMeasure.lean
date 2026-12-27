import Formalizations.CHBracket.PadSequence

/-!
# The induced weakly amenable, internally normal ultrafilter

Completeness below each ordinal follows by padding and diagonal
intersection. A counterexample in the filter would meet that diagonal
only below the given ordinal, contradicting the size requirement.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

theorem World.complement_mem {W : World} (a : K κ ∈ W.U)
    {A : Set (Stage κ)} (m : subsetCode A ∈ W.U) : subsetCode Aᶜ ∈ W.U :=
  section_of a (.neg (.mem 0 1)) ![subsetCode A] (by intro k;fin_cases k;exact m) _
    (fun _ => not_congr mem_code)

namespace NormalFamily
variable {V : World} {M : Part V} (d : NormalFamily M.X κ)
variable (s : M.Indexed κ) (u : ℵ₀ < κ)
include s

theorem ultra (A) (h : subsetCode A ∈ M.W.U) : A ∈ d.internal ∨ Aᶜ ∈ d.internal :=
  (d.decides _ (s.original (code_subset _) h)).imp
    (fun a => ⟨h,a⟩) (fun a => ⟨World.complement_mem s.contains h,a⟩)

include u

theorem complete (k : Stage κ) (v : Iio k → Set (Stage κ))
    (h : seq k (subsetCode ∘ v) ∈ M.W.U) (a : ∀ i, v i ∈ d.internal) :
    (⋂ i, v i) ∈ d.internal := by
  obtain ⟨w,g,b,e⟩ := World.pad s.contains h
  have pos (i : Stage κ) : w i ∈ d.internal := by
    rcases lt_or_ge i k with l|l
    · rw [b ⟨i,l⟩]
      exact a _
    rw [e _ l]
    exact d.total s u
  let D := {j | ∀ i < j, j ∈ w i}
  have t : D ∈ d.internal := d.normal s g pos
  refine (d.ultra s _ (World.sequence_inter s.contains h)).resolve_right ?_
  intro no
  have small : D ∩ (⋂ i, v i)ᶜ ⊆ Iio k := by
    intro j p
    by_contra l
    have le := le_of_not_gt (show ¬ j < k from l)
    refine p.2 (mem_iInter.mpr fun i => ?_)
    rw [← b i]
    exact p.1 i.val ((mem_Iio.mp i.property).trans_le le)
  exact (MeasureAt.initial k).not_ge ((d.two t.2 no.2).symm.trans_le (mk_le_mk_of_subset small))

def measure : ModelMeasure M.W κ where
  large := d.internal
  internal _ a := a.1
  proper a := d.proper u a.2
  total := d.total s u
  mono _ a _ b l := ⟨b,d.upward u a.2 (s.original (code_subset _) b) l⟩
  inter A a B b := by
    have h := World.intersection_mem s.contains a.1 b.1
    exact ⟨h,d.intersect u a.2 b.2 (s.original (code_subset _) h)⟩
  ultra := d.ultra s
  free i a := d.free u i a.2
  complete := d.complete s u
  amenable _ h := d.trace s h

theorem induced_normal : (d.measure s u).Normal := fun _ h t => d.normal s h t

end NormalFamily

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
