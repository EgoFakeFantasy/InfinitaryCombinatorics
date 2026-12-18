import InfinitaryCombinatorics.Forcing.Boolean.LocalAdditivity
import InfinitaryCombinatorics.Forcing.Boolean.ConcreteHechlerCategory

/-! Category, eventual difference and anti-localization in the localization model. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open BaireCategory Definable

def localCategory := joint allLarge antiTwo
def localCategoryTheory := YesMetaZFC.SetTheory.Theory.insert localCategory allLocalTheory
def buildLocalCategory := chainResult Localization.formula (joint allLocal localCategory)

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC)
local_alias "pairs" => pairing Z
include Z

/-- Recover the two Hartogs numbers from the original cardinal predicates. -/
theoremₛ to_base {w k c P} (hd : LongDom_d pairs w k c P) (next : NextCard_d pairs k c) :
    BaseValues_d pairs w k c P := by
  have two : FirstUncountable_d pairs k c := ⟨next.1,
    ZF.cardinal_not_le_member_l pairs (ZFC.models_zf_l Z) next.1 next.2.1,next.2.2⟩
  exact ⟨hd.1,read_first Z hd.2.1,read_first Z two,hd.2.2.2.1,hd.2.2.2.2.1⟩

/-- The high localization bounding number is enough for common
matching. The high ordinary bounding number gives common avoidance. -/
theoremₛ local_category (η : Env M 0) (sat : Formula.satisfies η largeLocalizer.formula) :
    Formula.satisfies η localCategory.formula := by
  obtain_dep ⟨w,k,c,P,h,hd,next,b,all,width,_,loc,_⟩ :=
    (largeLocalizer_sat_l pairs Z.1 η).mp sat
  have base := to_base Z hd next
  obtain ⟨hw,one,lt,py,card,dom⟩ := hd
  have bn := read_bound Z hw b
  have hits i (hi : M.mem i c) :=
    local_matches Z hw (card.1.1.mem hi) width (loc.2.2 i hi)
  obtain_dep ⟨S,N,space⟩ := universe_exists Z hw
  have cv := high_cover Z hw space py card bn hits
  obtain ⟨db,dd⟩ := difference_at Z hw py card (two_ways Z hw bn hits)
  refine (joint_iff η allLarge antiTwo).mpr ⟨?_,?_⟩
  · exact (allLarge_sat_l pairs Z.1 η).mpr ⟨w,k,c,P,S,N,base,
      at_high_b Z hw space py card bn cv⟩
  exact (antiTwo_sat_l pairs Z.1 η).mpr ⟨w,k,c,P,⟨hw,one,py,card,lt,dom,all.1⟩,
    next,all.2.1,all.2.2.1,db,dd,anti_all Z hw db dd⟩

end Iteration

theoremₛ Iteration.localization_category_result :
    Result.{0} Localization.formula (joint allLocal localCategory) false := by
  apply Iteration.localization_result.map
  apply Iteration.read_small (c := largeLocalizer)
  intro M z η sat
  obtain ⟨widths,old⟩ := Iteration.widths_read z η sat
  exact ⟨(joint_iff η allLocal localCategory).mpr ⟨Iteration.classify_local z η widths,
    Iteration.local_category z η old⟩,old⟩

theoremₛ derives_buildLocalCategory : Derives ZFC buildLocalCategory :=
  derives_chain_result _ _ Localization.chain Iteration.localization_category_result

theoremₛ localization_category_model : ∃ M : Structure.{1}, M.Models localCategoryTheory := by
  obtain_dep ⟨M,h⟩ := localization_all_model
  have z : M.Models ZFC :=
    ⟨h.1,fun s hs => h.2 s (.inr (.inr (.inr (.inr (.inr (.inl hs))))))⟩
  refine ⟨M,h.1,fun s hs => ?_⟩
  rcases hs with rfl | prev
  · have sat := h.2 largeLocalizer (.inr (.inr (.inl rfl)))
    rw [Structure.satisfiesSentence_iff] at sat ⊢
    exact fun f => Iteration.local_category z ⟨Fin.elim0,f⟩ (sat f)
  exact h.2 _ prev

theorem localization_category_concrete : Consistent localCategoryTheory := by
  obtain ⟨_,h⟩ := localization_category_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
