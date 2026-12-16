import InfinitaryCombinatorics.PCF.SpectralRankBook

/-!
# Regular rank accumulation and small covers

The threshold in a failure of rank separation can be retained
throughout a cover of cardinality strictly below it.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- Cofinality strictly below the given rank. -/
def RankLimit (Λ : Set Cardinal.{u}) (θ : Cardinal.{u}) : Prop :=
  ∀ ρ < θ, ∃ ν ∈ Λ, ρ < ν ∧ ν < θ

/-- A small cover has an accumulating piece at the same threshold. -/
theorem RankLimit.piece {Λ : Set Cardinal.{u}} (lim : RankLimit Λ θ)
    (reg : θ.IsRegular) (low : #I < θ)
    (F : I → Set Cardinal.{u}) (all : Λ ⊆ ⋃ i, F i) :
    ∃ i, RankLimit (F i) θ := by
  by_contra! h
  unfold RankLimit at h
  push Not at h
  choose ρ lo cap using h
  have bound := iSup_lt_of_lt_cof_ord (low.trans_eq reg.cof_ord.symm) lo
  obtain ⟨ν,mem,high,lt⟩ := lim _ bound
  obtain ⟨i,hi⟩ := mem_iUnion.mp (all mem)
  exact (cap i ν hi ((le_ciSup Cardinal.bddAbove_of_small i).trans_lt high)).not_gt lt

/-- Accumulation forces the indicated cardinality even for a set
in the universe of cardinals. -/
theorem RankLimit.large {Λ : Set Cardinal.{u}} (lim : RankLimit Λ θ)
    (reg : θ.IsRegular) (lt : μ < θ) :
    lift.{u+1} μ < #Λ := by
  classical
  by_contra! small
  rw [← mk_ord_toType μ,← lift_id'.{u,u+1} #Λ,lift_mk_le'] at small
  obtain ⟨e⟩ := small
  let F (i : Point μ) := {ν | ∃ h : ν ∈ Λ, e ⟨ν,h⟩ = i}
  have cover : Λ ⊆ ⋃ i, F i := fun ν h => mem_iUnion.mpr ⟨_,h,rfl⟩
  obtain ⟨i,hit⟩ := lim.piece reg ((mk_ord_toType _).trans_lt lt) F cover
  obtain ⟨ν,⟨h,p⟩,_,low⟩ := hit 0 (aleph0_pos.trans_le reg.aleph0_le)
  obtain ⟨δ,⟨g,q⟩,high,_⟩ := hit ν low
  exact high.ne (congrArg Subtype.val (e.injective (p.trans q.symm)))

end InfinitaryCombinatorics.PCF
