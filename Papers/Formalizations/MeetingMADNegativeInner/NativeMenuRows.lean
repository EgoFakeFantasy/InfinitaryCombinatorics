import Formalizations.MeetingMADNegativeGlobal.NativeLaverMenus
import Formalizations.MeetingMADNegativeInner.NativeTreePoison

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w K h J : M.Domain}

variable (M : Structure.{u}) in
set_predicate NativeMenuRowValue_d / nativeMenuRowValue_m (J i R) in M :=
  ⟪∀ B, B ∈ R ↔ entry_sat_l(i,B,J)⟫

theoremₛ native_menu_rows
    (hw : M.IsOmega w) (arity : M.IsSetFunctionFromTo pairs K w w)
    (width : M.IsSetFunctionFromTo pairs h w w)
    (menu : PacketMenus.Menu_d pairs w K h J) :
    ∃ P G, M.IsSetFunctionFromTo pairs G w P ∧
      (∀ i Menus, Entry_d M i Menus G → ∀ B, M.mem B Menus ↔ Entry_d M i B J) ∧
      ∀ i k b Menus, Entry_d M i k K → Entry_d M i b h → Entry_d M i Menus G →
        M.CardinalLessOrEqual pairs Menus b ∧ ∀ B, M.mem B Menus → M.MemberSubset B k := by
  obtain_dep ⟨V,pV⟩ := ZF.exists_powerSet zf w
  obtain_dep ⟨P,pP⟩ := ZF.exists_powerSet zf V
  have sub k i B (ik : Entry_d M i k K) (iB : Entry_d M i B J) :
      M.MemberSubset B k := by
    obtain_dep ⟨z,code,hz⟩ := iB
    obtain_dep ⟨i',hi',B',m,code',im,sub⟩ := menu.1 z hz
    obtain ⟨ei,eB⟩ := kpair_injective_l M code' code
    subst i'
    subst B'
    exact (arity.1.2 i m k im ik) ▸ sub
  let ρ := (Definable.nilEnv J).push J
  let φ : BinarySchema 1 := { code := closedₛ nativeMenuRowValue_m (.bound 2) (.bound 1) .newest }
  have read i R : φ.denote ρ i R ↔ NativeMenuRowValue_d M J i R :=
    readₛ nativeMenuRowValue_sat_l M Z.1 ((ρ.push i).push R) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := P) (by
    intro i hi
    obtain_dep ⟨b,_,ib⟩ := width.2.2 i hi
    obtain_dep ⟨R,rLaw,small⟩ := menu.2 i b ib
    obtain_dep ⟨k,hk,ik⟩ := arity.2.2 i hi
    have rp : M.mem R P := (pP R).mpr fun B bR =>
      (pV B).mpr (fun p hp => (hw.isOrdinal kp).transitive k hk p (sub k i B ik ((rLaw B).mp bR) p hp))
    exact ⟨R,rp,(read i R).mpr rLaw⟩)
  have graph i R (ir : Entry_d M i R G) : NativeMenuRowValue_d M J i R :=
    (read i R).mp (law i R ir)
  refine ⟨P,G,fn,graph,?_⟩
  intro i k b Menus ik ib iM
  obtain_dep ⟨R,rLaw,small⟩ := menu.2 i b ib
  have eq := Z.1.eq_of_same_members R Menus (fun B => (rLaw B).trans ((graph i Menus iM) B).symm)
  subst R
  exact ⟨small,fun B hB => sub k i B ik ((graph i Menus iM) B |>.mp hB)⟩

#print axioms native_menu_rows
end Formalizations.MeetingMADNegativeInner

