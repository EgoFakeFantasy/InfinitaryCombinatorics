import InfinitaryCombinatorics.Forcing.Boolean.Reading
import YesMetaZFC.SetTheory.Card.Basic
import YesMetaZFC.SetTheory.Kuratowski
import YesMetaZFC.SetTheory.Foundation
import YesMetaZFC.Tactic.Witness.Standard

/-! Pulling an internal small family back to an external list. For each
index choose a maximal preimage name. Its value at a fixed point need not
be a preimage there. Quantification over *mixed* indices recovers coverage. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

def Point.pairs (U : Point B) : kpair_convention_l.Interpretation U.model :=
  kpair_interpretation_l U.model U.extensional
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l U.models_zfc)))

def entry (x y f : Name B) : B :=
  value (args y f |>.push x)
    (Formula.orderedPairMem kpair_convention_l (.bound 0) (.bound 1) (.bound 2))

theorem entry_reads (x y f : Name B) :
    Reads (entry x y f) (fun U => U.model.PairMember U.pairs (U.proj x) (U.proj y) (U.proj f)) := by
  intro U
  unfold entry
  rw [← U.truth, Formula.satisfies_orderedPairMem_iff U.pairs]
  rfl

def injRegion (f : Name B) : B :=
  value (args f f) (Formula.isInjective kpair_convention_l (.bound 0))

theorem inj_reads (f : Name B) :
    Reads (injRegion f) (fun U => U.model.IsSetInjective U.pairs (U.proj f)) := by
  intro U
  unfold injRegion
  rw [← U.truth, Formula.satisfies_isInjective_iff U.pairs U.extensional]
  rfl

/-- The number of names needed is bounded by the size of the target
index type. No chain condition and no generic enumeration are needed. -/
theorem Point.small_cover {J : Type} (U : Point B) (X : U.model.Domain) (g : J → Name B)
    (h : U.model.CardinalLessOrEqual U.pairs X (U.proj (family g))) :
    ∃ t : J → Name B, U.model.MemberSubset X (U.proj (family t)) := by
  obtain ⟨F,hF,hinj⟩ := h
  obtain ⟨f,rfl⟩ := U.onto F
  have pre (j : J) := maximum (fun x => entry x (g j) f)
    (Reads.respects (R := fun V x => V.model.PairMember V.pairs x (V.proj (g j)) (V.proj f))
      (p := fun x => entry x (g j) f) (fun x => entry_reads x _ _))
  choose t ht using pre
  refine ⟨t, ?_⟩
  intro a ha
  obtain ⟨x,rfl⟩ := U.onto a
  have image := (Reads.someOf g (p := fun y => entry x y f)
    (R := fun V y => V.model.PairMember V.pairs (V.proj x) y (V.proj f))
    (fun y => entry_reads x y f) U).mpr (hF.2.2 _ ha)
  rw [U.mem, mem_family]
  apply U.mono ((U.inf _ _).mpr ⟨(inj_reads f U).mpr hinj, image⟩)
  rw [inf_iSup_eq]
  refine iSup_le fun j => le_iSup_of_le j (le_of_points fun V hV => ?_)
  rw [V.inf] at hV
  have hp := V.mono hV.2 ((le_iSup (fun z => entry z (g j) f) x).trans_eq (ht j).symm)
  exact (V.eq _ _).mp ((inj_reads f V).mp hV.1 _ _ _
    ((entry_reads x _ _ V).mp hV.2) ((entry_reads (t j) _ _ V).mp hp))

end InfinitaryCombinatorics.Forcing.Boolean
