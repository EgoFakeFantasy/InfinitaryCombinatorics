import CategoryOffers
import TraceSeed

/-! Realizing the chosen old real by dense trace requests. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

open RowQuotient Bounding

/-- Put all positive sections in the inner hull. Their number is
countable even when the forcing itself is large. -/
theoremₛ decision_seed (hw : M.IsOmega w) (words : Fseq_space_d pairs w w S)
    (D H : M.Domain) :
    ∃ Y, M.CardinalLessOrEqual pairs Y w ∧ ∀ i, M.mem i w → ∀ t, M.mem t S →
      ∃ A, M.mem A Y ∧ ∀ r, M.mem r A ↔ M.mem r D ∧ Mark_d M H i t r := by
  obtainₛ P,prod := ⟪w × S⟫ using pairs
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  have size := ZF.countable_product_l pairs zf hw refl (ZF.countable_fseq_l pairs zf hw refl words) prod
  let ρ := (Definable.nilEnv H).push H
  let φ : BinarySchema 1 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
  obtain_dep ⟨F,_,fn,law⟩ := request_graph Z φ ρ P D (fun u r => Entry_d M u r H)
    (fun u r => readₛ entry_sat_l M Z.1 ((ρ.push u).push r) (.bound 1) .newest (.bound 2))
  obtainₛ Y,ran := ⟪ranₛ(F)⟫
  refine ⟨Y,small_range Z (hw.isOrdinal kp) size fn.1 fn.2.1 ran,fun i hi t ht => ?_⟩
  obtain_dep ⟨u,ut⟩ := (pairs).total i t
  obtain_dep ⟨A,_,ua⟩ := fn.2.2 u ((prod u).mpr ⟨i,hi,t,ht,ut⟩)
  refine ⟨A,(ran A).mpr ⟨u,ua⟩,fun r => (law u A ua r).trans (and_congr Iff.rfl ?_)⟩
  constructor
  · exact fun h => ⟨u,ut,h⟩
  rintro ⟨v,vt,vr⟩
  exact kpair_unique_l M Z.1 vt ut ▸ vr

variable (M : Structure.{u}) in
set_predicate Enter_d / enter_m (S D V H x i r) in M :=
  ⟪liveRow_sat_l(S,D,V,H,r,i) → ∃ t ∈ S, t ⊆ x ∧ mark_sat_l(H,i,t,r)⟫

theoremₛ category_requests (hw : M.IsOmega w) (O : Cond_order_d M D V D)
    (pos : ¬ Meager_d M w S X) (count : M.CardinalLessOrEqual pairs N w)
    (seed : ∀ i, M.mem i w → ∀ t, M.mem t S →
      ∃ A, M.mem A N ∧ ∀ r, M.mem r A ↔ M.mem r D ∧ Mark_d M H i t r)
    (closed : RefinesIn M D V N) :
    ∃ x Q L, M.mem x X ∧ M.IsSetFunctionFromTo pairs Q w L ∧
      ∀ i E, Entry_d M i E Q → TraceDense_d M D V N E ∧
        ∀ r, M.mem r E → Enter_d M S D V H x i r := by
  obtain_dep ⟨x,hx,choice⟩ := meet_offers Z hw count pos D V H
  let ρ := (((((Definable.nilEnv w).push S).push D).push V).push H).push x
  let φ : BinarySchema 5 := {
    code := closedₛ enter_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i r : φ.denote ρ i r ↔ Enter_d M S D V H x i r :=
    readₛ enter_sat_l M Z.1 ((ρ.push i).push r)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨Q,L,seq,law⟩ := request_graph Z φ ρ w D _ rel
  refine ⟨x,Q,L,hx,seq,fun i E ie => ⟨?_,fun r hr => ((law i E ie r).mp hr).2⟩⟩
  intro q qd qn
  by_cases live : LiveRow_d M S D V H q i
  · have hi := seq.input_mem_of_pairMember ie
    obtain_dep ⟨t,ht,sub,r,rd,rq,mark⟩ := choice q qn i hi live
    obtain_dep ⟨A,an,rows⟩ := seed i hi t ht
    obtain_dep ⟨s,sn,sa,sq,_⟩ := closed A q q (fun r hr => ((rows r).mp hr).1)
      an qd qn qd qn ⟨r,(rows r).mpr ⟨rd,mark⟩,rq,rq⟩
    obtain ⟨sd,ok⟩ := (rows s).mp sa
    exact ⟨s,sd,sn,(law i E ie s).mpr ⟨sd,fun _ => ⟨t,ht,sub,ok⟩⟩,sq⟩
  exact ⟨q,qd,qn,(law i E ie q).mpr ⟨qd,fun h => (live h).elim⟩,O.refl q qd⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
