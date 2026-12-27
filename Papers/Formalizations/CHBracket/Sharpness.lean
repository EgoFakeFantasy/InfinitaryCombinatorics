import Formalizations.CHBracket.BinarySpectrum

/-!
# The exact bound and the equivalence question

In the same countermodel all nonempty finite palettes have the upper
bound two, and a single binary colouring witnesses that the upper
bound cannot be reduced. The implication and biconditional versions
of the question are provably equivalent.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

open Cubical

theorem question_iff_equivalence : Derives ZFC (iffSentence question equivalence) := by
  apply LargeModels.complete (.zf .extensionality)
  intro M z
  rw [iff_at,question_iff_at M.nonempty.some,equivalence_at]
  exact ⟨fun f => ⟨f,fun s => (neg_iff M.nonempty.some _).mpr fun h => excludes_at z h s⟩,
    fun e => e.mp⟩

theorem binary_of_native : Derives (ZFC_not_CH kpair_convention_l) binaryStrong := by
  apply LargeModels.complete (.inl (.zf .extensionality))
  intro M m
  have z : M.Models ZFC := ⟨m.1,fun _ h => m.2 _ (.inl h)⟩
  exact (binary_at z).mpr ((native_notCH_at (ZFC.models_zf_l z)).mpr (m.2 _ (.inr rfl)))

theorem binary_of_continuum : Derives ZFC (implies continuumTwo binaryStrong) := by
  apply LargeModels.complete (.zf .extensionality)
  intro M z
  exact (implication_at _ _).mpr fun h => (binary_at z).mpr ((implication_at _ _).mp
    (FirstOrderSemantics.sound_l (ZFC.models_zf_l z) continuum_imp) h)

theorem sharp_of_model (model : ∃ M : Structure.{1}, Setting M ∧ M.SatisfiesSentence twoColors ∧
    ¬ M.SatisfiesSentence strong) :
    Consistent (add binaryStrong (add twoColors (add (negate strong) (add continuumTwo ZFC)))) := by
  obtain ⟨M,m,thin,no⟩ := model
  have p := (binary_at m.zfc).mpr m.larger
  exact FirstOrderSemantics.consistent_l (insert_model (insert_model (insert_model
    (insert_model m.zfc m.cont) ((neg_iff M.nonempty.some _).mpr no)) thin) p)

theorem measurable_sharp {κ : Cardinal.{0}} (h : IsMeasurable κ) :
    Consistent (add binaryStrong (add twoColors (add (negate strong) (add continuumTwo ZFC)))) :=
  sharp_of_model (thin_model h.some.hasHulls)

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
