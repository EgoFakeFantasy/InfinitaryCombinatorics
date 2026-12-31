import Formalizations.CHBracket.PinnedOrdinals
import Formalizations.CHBracket.SentenceModels
import Formalizations.CHBracket.ObjectCardinal
import Formalizations.CHBracket.RamseyHulls
import Formalizations.CHBracket.Residues
import Formalizations.CHBracket.TwoInternal

/-!
# The finite bound and the failure of the full spectrum in one model

The same witnesses for the three ordinals are used in all clauses.
This includes all internal finite colourings, as well as the statement
about countably many colours.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

open Cubical
variable {κ : Cardinal.{0}}

theorem exact_truth [HasHulls κ] [OrderBot (Stage κ)] (M : Hull κ) :
    exactValue (B κ) κ = ⊤ := by
  refine top_unique (le_of_points fun U _ =>
    (readAt (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) U).mpr ?_)
  obtain ⟨P,hp⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  have cont := iteration_continuum M
  have card := U.long_continuum (aleph0_lt_aleph_one.trans M.large) cont hp
  refine ⟨_,P,⟨U.omega_name,U.first_of_no_enum cont.1,iteration_next M U card.1,hp,card⟩,?_⟩
  rw [ord_family κ.ord]
  exact ⟨all_finite _ (separated_ord _) (fun n _ => M.two) U,
    no_rainbow _ (separated_ord _) M.bracket U⟩

theorem full_truth [HasHulls κ] [OrderBot (Stage κ)] (M : Hull κ) :
    sentence (B κ) fullCountermodel = ⊤ := exact_full (exact_truth M)

theorem thin_model (h : HasHulls κ) :
    ∃ L : Structure.{1}, Setting L ∧ L.SatisfiesSentence twoColors ∧
      ¬ L.SatisfiesSentence strong := by
  obtain ⟨M⟩ := h.witness
  let := M.botStructure
  obtain ⟨U,t⟩ := Point.exists_point ((full_truth M).trans_ne top_ne_bot)
  let a := U.proj naturals
  have phi := (at_env _ a).mp ((U.sentence_iff _).mpr t)
  obtain ⟨w,k,c,P,bg,thin,no⟩ := (fullCountermodel_sat_l U.pairs U.extensional _).mp phi
  have fail := noStrong_excludes U.pairs (ZFC.models_zf_l U.models_zfc) ⟨w,k,c,P,bg,no⟩
  refine ⟨U.model,setting U.pairs U.models_zfc ⟨w,k,c,P,bg⟩,(at_env _ a).mpr ?_,
    fun yes => fail ((strong_sat_l U.pairs U.extensional _).mp ((at_env _ a).mp yes))⟩
  exact (finiteTheorem_sat_l U.pairs U.extensional _).mpr ⟨w,k,c,bg.1,bg.2.1,bg.2.2.1,thin⟩

theorem full_consistent (h : HasHulls κ) :
    Consistent (add twoColors (add (negate strong) (add continuumTwo ZFC))) := by
  obtain ⟨M,m,thin,no⟩ := thin_model h
  exact FirstOrderSemantics.consistent_l (insert_model
    (insert_model (insert_model m.zfc m.cont) ((neg_iff M.nonempty.some _).mpr no)) thin)

theorem measurable_full (h : IsMeasurable κ) :
    Consistent (add twoColors (add (negate strong) (add continuumTwo ZFC))) :=
  full_consistent h.some.hasHulls

theorem ramsey_full (h : IsStronglyRamsey κ) :
    Consistent (add twoColors (add (negate strong) (add continuumTwo ZFC))) :=
  full_consistent h.hasHulls

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
