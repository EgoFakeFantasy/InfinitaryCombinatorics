import Formalizations.CHBracket.CohenPreparation
import Formalizations.CHBracket.StrongForcing
import Formalizations.CHBracket.RowSentence
import Formalizations.CHBracket.CohenFactors
import Formalizations.CHBracket.CohenCapacity

/-!
# The positive direction is forceable over ZFC

The two steps combine into a single ground poset. The first step
forces CH and decides the ordinal for the second step. The second
step adds the Cohen edge reals.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Axiomatization Axiomatization.Inside

theorem positive_poset (z : M.Models ZFC) (count : Enumerated M) :
    ∃ C D, Cond_order_d M C D C ∧ (∃ p, M.mem p C) ∧
      ∀ V, Generic_d M C D C V →
        (extension_l M (ZFC.models_zf_l z) C D C V).Models positive := by
  obtain ⟨B,R,b,d,O,hb,_,pred⟩ := Cohen.choose_index z count
  obtain ⟨J,j⟩ := ZF.exists_cartesianProduct (ZFC.models_zf_l z) (pairing z) d d
  obtain ⟨C,D,⟨r⟩⟩ := Cohen.step z O hb J
  refine ⟨C,D,r.result,r.ne,fun V gen => ?_⟩
  obtain ⟨g,t,n,e,chk,full,inj,Q,L,H,spec,h,iso⟩ := r.factor gen
  obtain ⟨w,k,P,ch⟩ := pred _ g t n e chk
  have square := image_product_l (hEN := n.1)
    (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l n))) e inj full j
  obtain ⟨board⟩ := Cohen.board_ch n ch square spec
  obtain ⟨view⟩ := board.view h
  have y := view.positive_ch ch spec
  exact positive_iff.mpr ⟨preserves_zfc_l r.result z gen,
    (Cohen.transport iso _).mpr (positive_iff.mp y).2⟩

/-- The positive forcing prediction needs no large cardinal or cardinal arithmetic axiom. -/
theorem positive_in_zfc : Derives ZFC (forceable yesGoal) := by
  apply derive_countable (.zf .extensionality)
  intro N z count
  obtain ⟨C,D,r,p,h⟩ := positive_poset z count
  exact (forceable_iff _ z.1).mpr ⟨C,D,witness_of_all z count r p
    fun _ g => (positive_iff.mp (h _ g)).2⟩

theorem positive_over (z : M.Models ZFC) :
    ∃ C D, Witness_d (M := M) yesGoal C D ∧
      ∀ V, Generic_d M C D C V →
        (extension_l M (ZFC.models_zf_l z) C D C V).Models positive := by
  obtain ⟨C,D,h⟩ := (forceable_iff _ z.1).mp (FirstOrderSemantics.sound_l z positive_in_zfc)
  exact ⟨C,D,h,fun _ g => positive_iff.mpr
    ⟨preserves_zfc_l h.2.1 z g,h.all_generics (ZFC.models_zf_l z) g⟩⟩

theorem alternatives_iff_counter : Derives ZFC (iffSentence alternatives (forceable noGoal)) := by
  apply LargeModels.complete (.zf .extensionality)
  intro N z
  exact (iff_at _ _).mpr ((both_iff _ _).trans
    ⟨And.right,fun h => ⟨FirstOrderSemantics.sound_l z positive_in_zfc,h⟩⟩)

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
