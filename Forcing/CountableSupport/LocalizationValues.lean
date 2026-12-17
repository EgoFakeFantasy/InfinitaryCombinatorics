import LocalizationGeneric
import LocalizationChain
import DominatingRows
import MathiasSplitting
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-! The slalom at any strict prefix supplies a single strict bound
for the reals of that prefix. Uniformizing over cofinal stages gives
the upper bound for 𝔡, and common-prefix reading gives the lower
bound for 𝔟. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Localization
open Stem

variable (M : Structure.{u}) in
set_predicate Above_d / above_m (s i t) in M :=
  ⟪∀ a, entry_sat_l(i,a,s) → a ⊆ t⟫

theoremₛ majorant {w s} (hw : M.IsOmega w) (sl : Slalom_d pairs w s w) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ ∀ i t, Entry_d M i t g → Above_d M s i t := by
  obtain_dep ⟨Y,py,fn,width⟩ := sl
  let ρ := (Definable.nilEnv w).push s
  let φ : BinarySchema 1 := { code := closedₛ above_m (.bound 2) (.bound 1) .newest }
  have read i t : φ.denote ρ i t ↔ Above_d M s i t :=
    readₛ above_sat_l M Z.1 ((ρ.push i).push t) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,hg,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨a,ha,e⟩ := fn.2.2 i hi
    obtain_dep ⟨t,ht,sub⟩ := ZF.finite_nat_bound_l pairs zf hw ⟨i,hi,width i a e⟩ ((py a).mp ha)
    exact ⟨t,ht,(read i t).mpr (fun b h => fn.1.2 i a b e h ▸ sub)⟩)
  exact ⟨g,hg,fun i t h => (read i t).mp (law i t h)⟩

variable {ω δ F K γ D V b α B R : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U
local_alias "iter" => Row_iteration_d pairs false ω b (successor (Definable.nameSchema formula))
  (Definable.nilEnv ω) δ F K

theoremₛ dominate_prefix (hw : M.IsOmega ω) (it : iter)
    (lim : M.IsLimitOrdinal γ) (ha : M.mem α γ)
    (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) {j} (h : PrefixMap Z B R D V U j)
    {v : (later).Domain} (nat : (later).IsOmega v) :
    let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    ∃ g, (later).IsSetFunctionFromTo I g v v ∧ ∀ y,
      (later).IsSetFunctionFromTo I (j y) v v → Strict_d (later) v (j y) g := by
  intro I
  obtain_dep ⟨η,sat,H,sub,g⟩ := factor_after_for Z hw ordered it lim ha hb hr hd hv gen h
  obtain_dep ⟨w,wn,pos⟩ := (Stem.formula_iff h.zfc locStemTest catchTest η).mp sat
  have eq := PrefixMap.same_omega Z h (it.1.stages γ D V hd hv).order gen wn nat
  subst v
  obtain_dep ⟨s,sl,capture⟩ := slalom h.zfc ez wn pos j h.injective h.full sub g
  have sl' := sl
  obtain_dep ⟨d,fn,law⟩ := majorant ez nat sl
  obtain_dep ⟨_,_,sf,_⟩ := sl'
  refine ⟨d,fn,?_⟩
  intro y hy
  obtain_dep ⟨n,hn,tail⟩ := capture y (reflect_graph h.zfc ez j h.injective h.full hy)
  refine ⟨n,hn,?_⟩
  intro i hi ni x t ix it'
  obtain_dep ⟨a,ia⟩ := (sf.2.1 i).mp hi
  exact law i t it' a ia x (tail i hi ni a x ia ix)

theoremₛ exact_values {cf} (hw : M.IsOmega ω) (it : iter)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
      ∀ ν, (later).IsCofinality I ν (e γ) →
        LeastSize I ν (UnboundedFamily I (e ω)) ∧ LeastSize I ν (DominatingFamily I (e ω)) := by
  obtain_dep ⟨_,seq⟩ := hc.hasCofinalSequence
  have cc := Definable.chain Z formula chain hw it γ D V hd hv
  have pr := ccc_proper_l (it.1.stages γ D V hd hv).order Z hw cc
  have supp : Row_system_supp_d pairs true ω F := by
    intro α B hb p hp
    obtain_dep ⟨d,coord,fin⟩ := it.2.1 α B hb p hp
    exact ⟨d,coord,ZF.finite_countable_l pairs zf hw fin⟩
  obtain_dep ⟨ez,e,chk,full,inj,nat,both⟩ :=
    bounds_of_dominating Z hw it.1 supp pr hc large hd hv gen (by
      intro α B R ha hb hr ez j h v nat
      exact dominate_prefix Z hw it seq.isLimitOrdinal ha hb hr hd hv gen ez h nat)
  exact ⟨ez,e,chk,full,inj,nat,fun ν cof =>
    exact_bd ez nat cof.1 (both ν cof).1 (both ν cof).2⟩

end Localization
end InfinitaryCombinatorics.CountableSupport
