import Formalizations.CHBracket.PowerDiagonal

/-!
# Computing the image of the initial ordinal

Internal normality identifies the diagonal with κ. Its predecessors
are exactly the images of constant representatives below κ.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower
variable {W : World} {n m : ℕ}

namespace Source
variable (S : Source κ)

theorem bounded_constant {a : S.T} {i : Stage κ} (h : S.pred a (S.point i)) :
    ∃ k : Iio i, a.f =ᶠ[S.U] (S.point k.val).f := by
  have t : S.pred a S.diag := by
    refine (h.and (S.C.high i)).mono fun j l => ?_
    have b : idx i ∈ idx j := (idx_lt i j).mpr l.2
    exact (ZFSet.isOrdinal_toZFSet _).isTransitive.subset_of_mem b l.1
  obtain ⟨k,e⟩ := S.regressive t
  obtain ⟨j,u,v⟩ := (e.and h).exists
  have p : idx k ∈ idx i := (show (a.f j).val = idx k from congrArg Subtype.val u) ▸ (show (a.f j).val ∈ idx i from v)
  exact ⟨⟨_,(idx_lt _ _).mp p⟩,e⟩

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
  (S.j_val (DefRel.input S.k i)).trans (S.at_point i)

theorem diagonal : S.collapse S.diag = K κ := by
  apply ZFSet.ext
  intro z
  rw [S.predecessor,entries]
  constructor
  · rintro ⟨a,h,rfl⟩
    obtain ⟨i,e⟩ := S.regressive h
    exact ⟨i,((S.congruent e).trans (S.at_point i)).symm⟩
  rintro ⟨i,rfl⟩
  exact ⟨S.point i,(S.C.high i).mono (fun j l => (idx_lt _ _).mpr l),S.at_point i⟩

theorem moves : K κ ∈ S.j (K κ) := by
  rw [S.j_val ⟨K κ,S.k⟩]
  exact (S.predecessor _ _).mpr ⟨S.diag,Eventually.of_forall fun j => entry j,S.diagonal⟩

end Source

end InternalPower

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
