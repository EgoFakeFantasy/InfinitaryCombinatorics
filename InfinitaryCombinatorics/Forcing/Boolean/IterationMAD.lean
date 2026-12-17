import InfinitaryCombinatorics.Forcing.Boolean.IterationRead
import InfinitaryCombinatorics.Forcing.Boolean.AlmostDisjoint
import MathiasMad

/-! The internal MAD minimum gives a family of size at most κ. Its
size must equal κ by the small ordinal bound, so it also witnesses
the equinumerosity-based minimum of the Boolean library. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC) {w κ A x y : M.Domain}
  (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
include Z hw

theoremₛ overlap_iff (sub : M.MemberSubset x w) :
    Overlap_d M w x y ↔ MeetsInf_d M w x y := by
  unfold Overlap_d
  rw [cofinal_iff Z hw (fun n => M.mem n x ∧ M.mem n y)]
  constructor
  · intro h k hk
    obtain_dep ⟨n,_,kn,nx,ny⟩ := h k hk
    exact ⟨n,nx,ny,kn⟩
  intro h k hk
  obtain_dep ⟨n,nx,ny,kn⟩ := h k hk
  exact ⟨n,sub n nx,kn,nx,ny⟩

theoremₛ mad_iff : MaxAD_d pairs w A ↔ MadFamily_d pairs w A := by
  constructor
  · rintro ⟨many,⟨inf,ad⟩,maximal⟩
    refine ⟨many,fun a ha => ⟨(inf a ha).1,(large_iff Z hw (inf a ha).1).mp (inf a ha).2⟩,
      fun a ha b hb meet => ad a ha b hb ((overlap_iff Z hw (inf a ha).1).mpr meet),?_⟩
    rintro a ⟨sub,h⟩
    obtain_dep ⟨b,hb,meet⟩ := maximal a sub ((large_iff Z hw sub).mpr h)
    exact ⟨b,hb,(overlap_iff Z hw sub).mp meet⟩
  rintro ⟨many,inf,ad,maximal⟩
  refine ⟨many,⟨fun a ha => ⟨(inf a ha).1,(large_iff Z hw (inf a ha).1).mpr (inf a ha).2⟩,
    fun a ha b hb meet => ad a ha b hb ((overlap_iff Z hw (inf a ha).1).mp meet)⟩,?_⟩
  intro a sub h
  obtain_dep ⟨b,hb,meet⟩ := maximal a ⟨sub,(large_iff Z hw sub).mp h⟩
  exact ⟨b,hb,(overlap_iff Z hw sub).mpr meet⟩

theoremₛ mad_at (h : MadLeast_d pairs w κ) : ADAt_d pairs w κ := by
  have zf := ZFC.models_zf_l Z
  obtain_dep ⟨card,⟨F,size,good⟩,low⟩ := h
  have eq : M.Equinumerous pairs κ F := by
    by_contra n
    have lt : M.CardinalLess pairs F κ :=
      ⟨size,fun ⟨_,bij⟩ => n (ZF.exists_inverseBijection zf pairs bij)⟩
    obtain_dep ⟨μ,hm,le⟩ := ZF.ordinal_small_bound_l pairs zf card.1 lt
    exact low μ hm F le good
  refine ⟨card,⟨F,eq,(mad_iff Z hw).mpr good⟩,?_⟩
  rintro μ hm G ⟨_,bij⟩ maxG
  obtain_dep ⟨i,hi⟩ := ZF.exists_inverseBijection zf pairs bij
  exact low μ hm G ⟨i,hi.1⟩ ((mad_iff Z hw).mp maxG)

end Iteration
end InfinitaryCombinatorics.Forcing.Boolean
