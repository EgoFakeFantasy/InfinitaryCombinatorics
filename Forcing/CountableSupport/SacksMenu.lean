import SacksSide
import PPointLevels

/-! Finite-front choices for Sacks forcing in the ground model. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Sacks
open BinaryTree RowQuotient YesMetaZFC.SetTheory.Descriptive
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W K V R G U : M.Domain}
local_alias "poset" => BinaryTree.Order pairs w B S A T false

/-- The witnesses for the finitely many cones at height m have a
single common refinement, valid for requests of arbitrary length. -/
theoremₛ menu (hw : M.IsOmega w) (pos : poset) (base : PBase_d pairs w D)
    (same : ∀ q, M.mem q A → Entry_d M q R T → ∃ X, M.mem X D ∧ Possible_d M w A T H q X)
    (hp : M.mem p A) (pr : Entry_d M p R T) (hm : M.mem m w) :
    ∃ X, M.mem X D ∧ ∀ s, M.mem s p → M.IsSequenceOfLength pairs s m →
      Offers_d M w A H p s X := by
  obtainₛ L,level := ⟪s ∈ p | Formula.satisfies_isSequenceOfLength_iff(s,m)⟫ using pairs
  have h := ((pos.cond p).mp hp).1
  have fin := finite_level Z hw h.2.1 h.1 hm (L := L) fun s hs =>
    ⟨h.2.2.1.1 s ((level s).mp hs).1,((level s).mp hs).2⟩
  let ρ := ((((Definable.nilEnv w).push w).push A).push H).push p
  let φ : BinarySchema 4 := {
    code := closedₛ offers_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel s X : φ.denote ρ s X ↔ Offers_d M w A H p s X :=
    readₛ offers_sat_l M Z.1 ((ρ.push s).push X)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := L) (Y := D) (by
    intro s hs
    obtain_dep ⟨X,xd,ok⟩ := offer Z hw pos same hp pr ((level s).mp hs).1
    exact ⟨X,xd,(rel s X).mpr ok⟩)
  obtain_dep ⟨E,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have small : Finite_d pairs w E := by
    have fe : M.IsSetFunctionFromTo pairs f L E := by
      refine ⟨fn.1,fn.2.1,fun s hs => ?_⟩
      obtain_dep ⟨Y,_,sy⟩ := fn.2.2 s hs
      exact ⟨Y,(ran Y).mpr ⟨s,sy⟩,sy⟩
    apply ZF.finite_image_l pairs zf hw fin fe
    intro Y hy
    obtain_dep ⟨s,sy⟩ := (ran Y).mp hy
    exact ⟨s,fn.input_mem_of_pairMember sy,sy⟩
  obtain_dep ⟨X,xd,sub⟩ := PPoint.finite_refinement Z hw base small (by
    intro Y hy
    obtain_dep ⟨s,sy⟩ := (ran Y).mp hy
    exact fn.output_mem_of_pairMember sy)
  refine ⟨X,xd,fun s hs ls i hi => ?_⟩
  obtain_dep ⟨Y,_,sy⟩ := fn.2.2 s ((level s).mpr ⟨hs,ls⟩)
  obtain_dep ⟨q,hq,qp,sq,cone,hit⟩ := (rel s Y).mp (pick s Y sy) i hi
  exact ⟨q,hq,qp,sq,cone,fun x hx xx => hit x hx (sub Y ((ran Y).mpr ⟨s,sy⟩) x xx)⟩

theoremₛ choices {m}
    (ok : ∀ s, M.mem s p → M.IsSequenceOfLength pairs s m → Offers_d M w A H p s X)
    (hi : M.mem i w) :
    ∃ f, (∀ s, M.mem s p → M.IsSequenceOfLength pairs s m → ∃ r, Entry_d M s r f) ∧
      (∀ s r u, Entry_d M s r f → Entry_d M s u f → r = u) ∧
      ∀ s r, Entry_d M s r f → M.mem s p ∧ M.IsSequenceOfLength pairs s m ∧
        M.mem r A ∧ Response_d M H p X i s r := by
  obtainₛ L,level := ⟪s ∈ p | Formula.satisfies_isSequenceOfLength_iff(s,m)⟫ using pairs
  let ρ := ((((Definable.nilEnv w).push H).push p).push X).push i
  let φ : BinarySchema 4 := {
    code := closedₛ response_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel s r : φ.denote ρ s r ↔ Response_d M H p X i s r :=
    readₛ response_sat_l M Z.1 ((ρ.push s).push r)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := L) (Y := A) (by
    intro s hs
    obtain ⟨sp,ls⟩ := (level s).mp hs
    obtain_dep ⟨r,hr,good⟩ := ok s sp ls i hi
    exact ⟨r,hr,(rel s r).mpr good⟩)
  refine ⟨f,?_,fn.1.2,?_⟩
  · intro s hs ls
    obtain_dep ⟨r,_,sr⟩ := fn.2.2 s ((level s).mpr ⟨hs,ls⟩)
    exact ⟨r,sr⟩
  intro s r sr
  obtain ⟨sp,ls⟩ := (level s).mp (fn.input_mem_of_pairMember sr)
  exact ⟨sp,ls,fn.output_mem_of_pairMember sr,(rel s r).mp (pick s r sr)⟩

end Sacks
end InfinitaryCombinatorics.CountableSupport
