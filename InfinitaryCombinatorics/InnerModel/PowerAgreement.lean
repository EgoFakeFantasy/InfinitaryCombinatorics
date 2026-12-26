import InfinitaryCombinatorics.InnerModel.HereditaryComparison

/-! # Agreement on the power set and the constructible square graph

At the successor computed in K, agreement on subsets is equivalent to
constructibility of the whole hereditary region. The square graph
obtained at this height is the original constructible one.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square

section
variable (p : M.Models KP)

set_predicate RegionAgreement / regionAgreement_m (w a t H) in M using p, (kp_pair_l p), p.1 :=
  ⟪(CorePowerAgreement(w,a) ↔ ∀ x ∈ H, l_sat_l(x)) ∧
    ((∀ x ∈ H, l_sat_l(x)) ↔ l_sat_l(H)) ∧
    (CorePowerAgreement(w,a) → InnerNext_d(a,t) ∧ InnerSystem_d(a,t))⟫

set_predicate AgreementLaw / agreementLaw_m () in M using p, (kp_pair_l p), p.1 :=
  ⟪∀ w a t H, Formula.satisfies_isOmega_iff(w) → w ∈ a →
    Formula.satisfies_isCardinal_iff(a) → Dj_successor_region_d(w,a,t,H) →
    RegionAgreement(w,a,t,H)⟫

end

section
variable (C : M.Models ZFC) {w : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z w
variable (hw : M.IsOmega w)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨w, dj_core_ordinal_l Z w (hw.isOrdinal k)⟩ : D.Domain)
include hw

theoremₛ regionAgreement {a t H}
    (wa : M.mem w a) (ca : M.IsCardinal I a) (reg : Dj_successor_region_d k w a t H) :
    RegionAgreement k w a t H := by
  obtain_dep ⟨b, u, A, rfl, rfl, rfl, cb, ht, hh⟩ := (dj_successor_region_l Z hw).mp reg
  have inf : D.IsInfiniteCardinal J o b :=
    ⟨cb, ZF.exists_inclusionInjection W J (cb.1.transitive o wa)⟩
  have regular := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) (dj_core_omega_l Z hw) inf ht
  have bu := (ht.2 b cb.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
  have power : CorePowerAgreement k w b.val ↔ ∀ x, M.mem x A.val → L_d x :=
    ⟨fun h => h.region Z hw wa ca reg, region_to_power C hw regular bu hh⟩
  obtain_dep ⟨B, F, G, tab⟩ := localCharts_of_core C hw wa cb ht
  have eq : B = A.val := Z.1.eq_of_same_members _ _ fun x =>
    (tab.1.2.2.2.2 x).trans (reg.2.2.2.2 x).symm
  subst B
  have cmp := fun h => innerNext_of_charts Z tab h
  refine ⟨power, ⟨?_, fun h _ m => l_transitive_l (ZF.models_kpi_l Z) h m⟩, ?_⟩
  · intro inL
    let c : (innerModel Z).Domain := ⟨b.val, l_ordinal_l (ZF.models_kpi_l Z) ca.1⟩
    let r : (innerModel Z).Domain := ⟨u.val, l_ordinal_l (ZF.models_kpi_l Z) (cmp inL).1⟩
    let W' := l_model_zf_l Z
    have cn := (innerNext_iff Z c r).mp (cmp inL)
    obtain_dep ⟨R, hr⟩ := ZF.h_exists_l (pairs W') W' (cn.isCardinal W' (pairs W'))
    have eq := hereditary_eq_in_L C hw (u := r) rfl wa cb ht hh hr inL
    exact eq.symm ▸ R.property
  · intro agree
    have n := cmp (power.mp agree)
    obtain_dep ⟨δ, _, next, graph⟩ := constructible_graph Z ca.1
    exact ⟨n, (InnerNext_d.unique Z next n) ▸ graph⟩

end

def powerAgreement : Sentence := ⟨agreementLaw_m, agreementLaw_m_freeClosed⟩

theoremₛ powerAgreement_iff (Z : M.Models ZF) :
    M.SatisfiesSentence powerAgreement ↔ AgreementLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed powerAgreement f).symm.trans
    (agreementLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ powerAgreement_derives : Derives ZFC powerAgreement := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  apply (powerAgreement_iff (ZFC.models_zf_l C)).mpr
  exact fun _ _ _ _ hw => regionAgreement C hw

end InfinitaryCombinatorics.DoddJensen
