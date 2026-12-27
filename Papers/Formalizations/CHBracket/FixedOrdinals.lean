import Formalizations.CHBracket.DiagonalEmbedding

/-!
# The ordinals below κ are fixed

A representative below a constant ordinal below κ is constant on a
measure-one set. This uses completeness only for that initial segment.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal Filter
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
namespace Reflection
variable {κ : Cardinal.{0}} {m : MeasureAt κ} {n : ℕ}
namespace Samples
variable (S : Samples m)

def cardRep : S.tgt := S.const ⟨_,S.base⟩
def position (i : Stage κ) : S.src :=
  ⟨ordNode m.unc.le i,S.down _ S.base _ (entry i)⟩
def point (i : Stage κ) : S.tgt := S.const (S.position i)

theorem bounded_constant {a : S.tgt} {i : Stage κ} (h : S.pred a (S.point i)) :
    ∃ k : Iio i, a.val =ᶠ[m.U] (S.point k.val).val := by
  apply m.one (P := fun k : Iio i => fun j => a.val j = (S.point k.val).val j)
    (MeasureAt.initial i)
  refine h.mono fun j hj => ?_
  obtain ⟨k,e⟩ := below.mp (show (a.val j).val ∈ idx i from hj)
  exact ⟨k,Subtype.ext e.symm⟩

theorem at_point (i : Stage κ) : S.collapse (S.point i) = idx i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply ZFSet.ext
    intro z
    rw [S.predecessor,below]
    constructor
    · rintro ⟨a,h,rfl⟩
      obtain ⟨k,e⟩ := S.bounded_constant h
      exact ⟨k,((S.congruent e).trans (ih k.val k.property)).symm⟩
    rintro ⟨k,rfl⟩
    exact ⟨S.point k.val,Eventually.of_forall fun _ => (idx_lt _ _).mpr k.property,
      ih k.val k.property⟩

theorem fixed (i : Stage κ) : S.j (idx i) = idx i :=
  (S.j_val (S.position i)).trans (S.at_point i)

theorem inside {a b : S.tgt} (ha : S.pred a S.cardRep) (h : S.pred b a) :
    S.pred b S.cardRep :=
  (show ∀ᶠ i in m.U, (a.val i).val ∈ K κ from ha).and h |>.mono
    fun _ p => (ZFSet.isOrdinal_toZFSet κ.ord).isTransitive.subset_of_mem p.1 p.2

end Samples
end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
