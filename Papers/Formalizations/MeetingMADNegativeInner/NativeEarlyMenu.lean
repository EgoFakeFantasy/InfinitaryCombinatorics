import Formalizations.MeetingMADNegativeInner.NativeLocalMenusPrune
import Formalizations.MeetingMADNegativeInner.NativeMenuCost

/-! The union of the menus at nodes whose actual addresses are
below i has a ground internal finite bound fixed before the name. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (M : Structure.{u}) in
set_predicate EarlyMenu_d / earlyMenu_m (X e G i V j) in M :=
  ⟪∃ x ∈ X, entry_sat_l(x,j,e) ∧ ∃ J, entry_sat_l(x,J,G) ∧ entry_sat_l(i,V,J)⟫

variable {w X S e G P₂ P i k m : M.Domain}

theoremₛ early_menu_union_bound (hw : M.IsOmega w)
    (addr : M.IsSetInjectionFromTo pairs e S w)
    (gf : M.IsSetFunctionFromTo pairs G X P₂)
    (pow : M.IsPowerSetOf P w)
    (hi : M.mem i w) (cost : MenuCost_d pairs w i k)
    (menus : ∀ x J, Entry_d M x J G →
      M.IsSetFunctionFromTo pairs J w P ∧ ExpMenus_d pairs w J) :
    ∃ L, M.MemberSubset L m ∧ M.CardinalLessOrEqual pairs L k ∧
      ∀ x j J V v, M.mem x X → Entry_d M x j e → M.mem j i →
        Entry_d M x J G → Entry_d M i V J → M.mem v V → M.mem v m → M.mem v L := by
  obtain_dep ⟨s,B,ss,pB,n,hn,sn,bn,P',prod,cap,pos⟩ := cost
  obtainₛ Y,yLaw := ⟪V ∈ P | ∃ j ∈ i, EarlyMenu_d(X,e,G,i,V,j)⟫
  let ρ := (((Definable.nilEnv X).push X).push e).push G |>.push i
  let φ : BinarySchema 4 := {code := closedₛ earlyMenu_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have law V j : φ.denote ρ V j ↔ EarlyMenu_d M X e G i V j :=
    readₛ earlyMenu_sat_l M Z.1 ((ρ.push V).push j) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,ff,selected⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := Y) (Y := i) (by
    intro V hV
    obtain_dep ⟨j,hj,hit⟩ := ((yLaw V).mp hV).2
    exact ⟨j,hj,(law V j).mpr hit⟩)
  have fi : M.IsSetInjectionFromTo pairs f Y i := by
    refine ⟨ff,?_⟩
    intro V W j Vj Wj
    obtain_dep ⟨x,hx,xj,J,xJ,iV⟩ := (law V j).mp (selected V j Vj)
    obtain_dep ⟨y,hy,yj,K,yK,iW⟩ := (law W j).mp (selected W j Wj)
    have ex := addr.2 x y j xj yj
    subst y
    have eJ := gf.1.2 x J K xJ yK
    subst K
    exact (menus x J xJ).1.1.2 i V W iV iW
  have in' : M.MemberSubset i n := fun a ha => sn a ((ss a).mpr (Or.inl ha))
  obtain_dep ⟨g,gi⟩ := ZF.exists_inclusionInjection zf pairs in'
  have yn : M.CardinalLessOrEqual pairs Y n := ZF.exists_compositionInjection zf pairs fi gi
  have vcap (V) (hV : M.mem V Y) : M.CardinalLessOrEqual pairs V n := by
    obtain_dep ⟨j,hj,x,hx,xj,J,xJ,iV⟩ := ((yLaw V).mp hV).2
    obtain_dep ⟨s',B',ss',pB',h⟩ := (menus x J xJ).2 i hi V iV
    have es := ss'.eq Z.1 ss
    subst s'
    have eB : B'=B := Z.1.eq_of_same_members _ _ (fun a => (pB' a).trans (pB a).symm)
    subst B'
    obtain_dep ⟨f,fi⟩ := h
    obtain_dep ⟨g,gi⟩ := bn
    exact ZF.exists_compositionInjection zf pairs fi gi
  obtain_dep ⟨W,union⟩ := KP.exists_union kp Y
  have wc := ZFC.union_bound_l pairs Z yn union vcap prod
  obtainₛ L,lLaw := ⟪v ∈ m | v ∈ W⟫
  have subW : M.MemberSubset L W := fun v hv => ((lLaw v).mp hv).2
  obtain_dep ⟨l,li⟩ := ZF.exists_inclusionInjection zf pairs subW
  obtain_dep ⟨f,fi⟩ := wc
  obtain_dep ⟨g,gi⟩ := cap
  obtain_dep ⟨d,di⟩ := ZF.exists_compositionInjection zf pairs li fi
  refine ⟨L,fun v hv => ((lLaw v).mp hv).1,ZF.exists_compositionInjection zf pairs di gi,?_⟩
  intro x j J V v hx xj ji xJ iV hv vm
  have vY := (yLaw V).mpr ⟨(menus x J xJ).1.output_mem_of_pairMember iV,j,ji,x,hx,xj,J,xJ,iV⟩
  exact (lLaw v).mpr ⟨vm,(union v).mpr ⟨V,vY,hv⟩⟩

#print axioms early_menu_union_bound
end Formalizations.MeetingMADNegativeInner
