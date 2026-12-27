import Formalizations.CHBracket.SharedSource
import Formalizations.CHBracket.JointModels
import Formalizations.CHBracket.LocalResult

/-!
# The two joint theories from strongly Ramsey cardinals

Haoxuan Ye

The finite-palette input comes from the parameterized choice of a single
source model, made after receiving the colouring names. Transport along
the isomorphism of countable support limits keeps the checked ordinals.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
variable {L : World → Prop}

section Charts
variable [OrderBot (Stage κ)]

theorem exact_from_supply (h : Supply κ L) : exactValue (B κ) κ = ⊤ := by
  have := h.sectionNine.hasHulls
  obtain ⟨M⟩ := h.sectionNine.hasHulls.witness
  refine top_unique (le_of_points fun U _ =>
    (readAt (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) U).mpr ?_)
  obtain ⟨P,hp⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  have cont := iteration_continuum M
  have card := U.long_continuum (aleph0_lt_aleph_one.trans M.large) cont hp
  refine ⟨_,P,⟨U.omega_name,U.first_of_no_enum cont.1,iteration_next M U card.1,hp,card⟩,?_⟩
  rw [ord_family κ.ord]
  exact ⟨all_finite _ (separated_ord _) (fun _ _ => h.two) U,
    no_rainbow _ (separated_ord _) (bracket_of_boolean_three h.two) U⟩

variable (T : System.{0} (WithTop (Stage κ))) (it : CS.Iterates T (@Chip (Stage κ) _))

include it in
theorem iteration (h : Supply κ L) : IterationConclusion κ (T.BA ⊤) := by
  obtain ⟨e⟩ := CS.fullIso it
  have := h.sectionNine.hasHulls
  exact along e (exact_from_supply h) (fun _ _ _ => h.two)

include it in
theorem stronglyRamsey_presentations (h : IsStronglyRamsey κ) :
    Unordered.Bound κ (T.BA ⊤) ∧
      (∀ t, negative t → sentence (T.BA ⊤) t = ⊤) ∧
      ∀ b : T.BA ⊤, b ≠ ⊥ → ∃ U : Point (T.BA ⊤), U.holds b ∧ U.model.Models negative := by
  have a := iteration T it (stronglyRamsey_iff_supply.mp h)
  exact ⟨⟨a,Unordered.holds a,Unordered.iteration_class a⟩,forced a⟩

end Charts

theorem separate_from_supply (h : Supply κ L) :
    Consistent positive ∧ Consistent negative ∧
      Splits common Unordered.strong ∧ Splits ZFC Unordered.question := by
  obtain ⟨M⟩ := h.sectionNine.hasHulls.witness
  let := M.botStructure
  exact separate (iteration _ (CS.charts _) h)

theorem stronglyRamsey (h : IsStronglyRamsey κ) :
    Consistent positive ∧ Consistent negative ∧
      Splits common Unordered.strong ∧ Splits ZFC Unordered.question :=
  separate_from_supply (stronglyRamsey_iff_supply.mp h)

theorem sectionNine (h : SectionNine κ) :
    Consistent positive ∧ Consistent negative ∧
      Splits common Unordered.strong ∧ Splits ZFC Unordered.question :=
  separate_from_supply (sectionNine_iff_supply.mp h)

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
