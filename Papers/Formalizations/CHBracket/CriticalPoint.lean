import Formalizations.CHBracket.FixedOrdinals

/-!
# The image of κ is strictly larger

For a measure that is not normal the diagonal need not collapse to κ.
Take a minimal nonconstant representative below the image of κ. Its
predecessors collapse exactly to the smaller ordinals.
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

def unbounded : Set S.tgt :=
  {a | S.pred a S.cardRep ∧ ∀ i, ¬ a.val =ᶠ[m.U] (S.point i).val}

theorem diagonal_nonconstant : S.unbounded.Nonempty := by
  refine ⟨⟨_,S.diagonal⟩,Eventually.of_forall (fun j => entry j),?_⟩
  intro i e
  obtain ⟨j,h,n⟩ := (e.and (m.free i)).exists
  exact n (idx_inj (congrArg Subtype.val h))

theorem above {a : S.tgt} (h : a ∈ S.unbounded) (i : Stage κ) : S.pred (S.point i) a := by
  rcases m.dichotomy (fun j => (a.val j).val ∈ idx i) with l|l
  · obtain ⟨k,t⟩ := S.bounded_constant (i := i) (a := a) l
    exact (h.2 k.val t).elim
  rcases m.dichotomy (fun j => (a.val j).val = idx i) with q|q
  · exact (h.2 i (q.mono fun _ e => Subtype.ext e)).elim
  have small : ∀ᶠ j in m.U, (a.val j).val ∈ K κ := h.1
  refine (small.and (l.and q)).mono fun j p => ?_
  obtain ⟨k,hk⟩ := entries.mp p.1
  change idx i ∈ (a.val j).val
  rw [← hk,idx_lt]
  exact lt_of_le_of_ne (le_of_not_gt fun v => p.2.1 (hk ▸ (idx_lt k i).mpr v))
    (fun e => p.2.2 (hk.symm.trans (congrArg idx e.symm)))

theorem moves : K κ ∈ S.j (K κ) := by
  obtain ⟨a,h,minimal⟩ := S.wf.has_min S.unbounded S.diagonal_nonconstant
  have eq : S.collapse a = K κ := by
    apply ZFSet.ext
    intro z
    rw [S.predecessor,entries]
    constructor
    · rintro ⟨b,hb,rfl⟩
      have constant : ∃ i, b.val =ᶠ[m.U] (S.point i).val := by
        by_contra bad
        exact minimal b ⟨S.inside h.1 hb,fun i e => bad ⟨i,e⟩⟩ hb
      obtain ⟨i,t⟩ := constant
      exact ⟨i,((S.congruent t).trans (S.at_point i)).symm⟩
    rintro ⟨i,rfl⟩
    exact ⟨S.point i,S.above h i,S.at_point i⟩
  have jK : S.j (K κ) = S.collapse S.cardRep := S.j_val ⟨_,S.base⟩
  rw [jK]
  exact (S.predecessor _ _).mpr ⟨a,h.1,eq⟩

end Samples
end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
