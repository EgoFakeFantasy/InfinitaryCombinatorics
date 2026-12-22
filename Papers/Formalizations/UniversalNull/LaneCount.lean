import Formalizations.UniversalNull.LanePack

/-! Cancel the common finite factor after encoding the copied bits. The
cost of the inverse image is bounded by the number of exceptional outputs. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable {Q f' g' : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (both : Twin_d pairs w P f g)
    (hd : M.mem d w) (back : Modulus_d M g d r)
    (law : ∀ y, M.mem y P → ∀ j, M.mem j w → ¬ M.mem j d →
      ∃ u, M.mem u w ∧ Copies_d M f r y j u)
include hw py both hd back law

theoremₛ copied_upper (hn : M.mem n w) (hm : M.mem m w) (rm : M.MemberSubset r m)
    (ahead : Modulus_d M f m n) (pre : Pre_d M P f X Y) (dec : Decided_d M P X n)
    (hk : M.mem k w) (sum : plus l d k)
    (pe : pow E k) (pq : pow Q l) (pu : pow U n) (pv : pow V m)
    (wa : Words_d M n X A) (wb : Words_d M m Y B)
    (cost : Upper_d pairs Q A U) : Upper_d pairs E B V := by
  obtainₛ D,pd := ⟪𝒫(d)⟫
  obtainₛ L,de := ⟪D × E⟫ using pairs
  obtainₛ S,eb := ⟪E × B⟫ using pairs
  obtainₛ K,us := ⟪U × S⟫ using pairs
  obtainₛ T,uv := ⟪U × V⟫ using pairs
  have cap := weaker Z cost (Prefix.power_count Z hw py hd hk sum pd pe pq de).1 (CantorMass.refl Z A)
  obtain_dep ⟨I,la,J,inj⟩ := cap
  have nw := (hw.isOrdinal kp).transitive.memberSubset hn
  have mw := (hw.isOrdinal kp).transitive.memberSubset hm
  let η := (((((((Definable.nilEnv w).push w).push f).push r).push d).push n).push m).push J
  let φ : BinarySchema 7 := {
    code := closedₛ packet_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest }
  have spec a b : φ.denote η a b ↔ Packet_d M w f r d n m J a b :=
    readₛ packet_sat_l M Z.1 ((η.push a).push b) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨h,fn,enc⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := K) (Y := T) (by
    intro a ha
    obtain_dep ⟨b,hb,ok⟩ := packet_exists Z py both nw back inj pre dec pd pu pv wa wb de la eb us uv ha
    exact ⟨b,hb,(spec a b).mpr ok⟩)
  have fb := ZF.finite_subset_l pairs zf (small_words Z hw hm pv)
    (show M.MemberSubset B V from fun y h => (pv y).mpr ((wb y).mp h).2)
  have fs := ZF.finite_product_l pairs zf hw (small_words Z hw hk pe) fb eb
  refine ⟨S,eb,divide Z hw fs (small_words Z hw hn pu) ((pu n).mpr (fun _ h => h))
    us uv ⟨h,fn,?_⟩⟩
  intro a p b ab pb
  exact packet_inj Z py both nw rm back ahead law mw inj
    ((spec a b).mp (enc a b ab)) ((spec p b).mp (enc p b pb))

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
