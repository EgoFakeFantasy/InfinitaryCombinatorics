import CantorEscape
import InternalComposition

/-! Localization reduces to the null ideal under inclusion. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

open WidthCoding

/-- The map on reals is the limsup of the selected cells. The map
on null sets is the list of exceptional columns of a positive
complement. A single schedule works for the entire morphism. -/
theoremₛ from_local {Slot : M.Domain → Prop} {R' : M.Domain → M.Domain → Prop}
    (hw : M.IsOmega w) (power : pow P w) (fh : M.IsSetFunctionFromTo pairs h w w)
    (scale : ∀ i l, ent i l h → Scale_d pairs i l)
    (slots : ∀ s, M.mem s S ↔ Slot s)
    (introSlot : ∀ s, M.IsSetRelationOn pairs s w → WidthCoding.Bounded pairs w h s → Slot s)
    (capture : ∀ g s, Captures M w g s → R' g s) :
    (localization pairs w Slot R').Reduces (inclusion pairs w P) pairs := by
  obtain_dep ⟨I,mem⟩ := ideal Z w P
  obtain_dep ⟨B,dict⟩ := book Z w P
  obtain_dep ⟨F,names⟩ := countable_book Z hw power dict
  obtain_dep ⟨E,g⟩ := grid Z hw
  obtainₛ N,space := ⟪w ⟶ w⟫ using pairs
  let ρ := (((Definable.nilEnv w).push w).push P).push E
  let φ : BinarySchema 3 := {
    code := closedₛ target_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel f Y : φ.denote ρ f Y ↔ Target_d M w P E f Y :=
    readₛ target_sat_l M Z.1 ((ρ.push f).push Y)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨a,fa,enc⟩ := select_map Z φ ρ space mem rel (fun _ => target Z hw power g)
  let ρ := ((((Definable.nilEnv w).push w).push P).push E).push F
  let φ : BinarySchema 4 := {
    code := closedₛ trap_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel X s : φ.denote ρ X s ↔ Trap_d pairs w P E F X s :=
    readₛ trap_sat_l pairs Z.1 ((ρ.push X).push s)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨b,fb,dec⟩ := select_map Z φ ρ mem slots rel (by
    intro X small
    obtain_dep ⟨s,graph,bound,law⟩ := trap Z hw power g dict names fh scale small
    exact ⟨s,introSlot s graph bound,law⟩)
  exact ⟨a,b,fa,fb,fun f Y X s _ _ fy xs sub => capture f s
    (captures Z hw power g dict names (enc f Y fy) (dec X s xs) sub)⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
