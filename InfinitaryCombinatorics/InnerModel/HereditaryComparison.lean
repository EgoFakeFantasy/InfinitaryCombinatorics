import InfinitaryCombinatorics.InnerModel.CoreCoding
import InfinitaryCombinatorics.InnerModel.SuccessorCharts

/-! # Comparing H of K with H of L

For an ambient uncountable cardinal a, write t for its successor in K.
Agreement on subsets of a implies that t is also the successor in L
and the two hereditary regions are the same set. Conversely,
constructibility of the region implies agreement on all subsets of a.
This part does not assume covering or ambient correctness of t.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square

section
variable (Z : M.Models ZF) {w a t H : M.Domain}
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z w
variable (hw : M.IsOmega w)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l

include hw in
theoremₛ core_region_transitive_bound {x : M.Domain}
    (reg : Dj_successor_region_d k w a t H) (xh : M.mem x H) :
    ∃ T, M.TransitiveSet T ∧ M.mem x T ∧ Dj_small_d k w a T := by
  obtain_dep ⟨T, i, it, tr, xt, small⟩ := (reg.2.2.2.2 x).mp xh
  let u : D.Domain := ⟨T, small.1⟩
  let b : D.Domain := ⟨i, dj_core_ordinal_l Z _ (reg.2.2.1.mem it)⟩
  let v : D.Domain := ⟨a, dj_core_ordinal_l Z _ reg.1⟩
  have ia := (reg.2.2.2.1 i (reg.2.2.1.mem it)).mp it
  obtain_dep ⟨_, ub⟩ := dj_small_core_l Z hw (a := u) (d := b) small
  obtain_dep ⟨_, bv⟩ := dj_small_core_l Z hw (a := b) (d := v) ia
  exact ⟨T, tr, xt, dj_core_small_l Z hw (a := u) (d := v)
    (ZF.exists_compositionInjection W J ub bv)⟩

include hw in
theoremₛ CorePowerAgreement.region (agree : CorePowerAgreement k w a)
    (wa : M.mem w a) (ca : M.IsCardinal I a) (reg : Dj_successor_region_d k w a t H) :
    ∀ x, M.mem x H → L_d x := by
  intro x xh
  obtain_dep ⟨T, tr, xt, sm⟩ := core_region_transitive_bound Z hw reg xh
  exact l_transitive_l (ZF.models_kpi_l Z) (agree.transitive Z hw wa ca tr sm) xt

/-- The table already gives each injection as a member of H.
No fresh choice of size witnesses in L is necessary. -/
theoremₛ innerNext_of_charts {F G}
    (tab : LocalCharts k w a t H F G) (inL : ∀ x, M.mem x H → L_d x) :
    InnerNext_d k a t := by
  refine ⟨tab.1.2.2.1, fun i oi => ⟨?_, ?_⟩⟩
  · intro it
    obtain_dep ⟨f, fh, _, inj⟩ := chart_injection k tab.2.2.2.2.2 it
    exact ⟨f, inL f fh, inj⟩
  · rintro ⟨f, lf, inj⟩
    exact (tab.1.2.2.2.1 i oi).mpr
      ⟨dj_core_ordinal_l Z _ oi, f, dj_core_of_single_l Z (.inl lf), inj⟩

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

variable {a t H : D.Domain}

theoremₛ region_to_power (reg : D.IsRegularCardinal J t)
    (at' : D.mem a t) (hh : H_d J t H) (inL : ∀ x, M.mem x H.val → L_d x) :
    CorePowerAgreement k w a.val := by
  intro X cx sub
  let u : D.Domain := ⟨X, cx⟩
  have ah := ZF.h_ordinal_l J W reg.isLimitOrdinal hh at'
  exact inL X (ZF.h_subsets_l J W reg.isLimitOrdinal hh ah u fun x hx => sub x.val hx)

local_alias "L" => innerModel Z
local_alias "V" => l_model_zf_l Z
local_alias "P" => kp_pair_l (ZF.modelsKP V)

/-- Equality of the two actual H-sets. The backward inclusion uses only
that L is contained in K. For the forward inclusion the bounding graph,
not merely its source, has to be constructible. -/
theoremₛ hereditary_eq_in_L {u A : L.Domain} (ut : u.val = t.val)
    (wa : M.mem w a.val) (ca : D.IsCardinal J a) (ht : D.IsHartogsNumber J t a)
    (hh : H_d J t H) (ha : H_d P u A) (inL : ∀ x, M.mem x H.val → L_d x) :
    H.val = A.val := by
  have inf : D.IsInfiniteCardinal J o a :=
    ⟨ca, ZF.exists_inclusionInjection W J (ca.1.transitive o wa)⟩
  have ho := dj_core_omega_l Z hw
  have reg := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) ho inf ht
  have at' := (ht.2 a ca.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
  have wt := ht.1.transitive a at' o wa
  have im := dj_core_inner_l Z w
  apply Z.1.eq_of_same_members
  intro x
  constructor
  · intro xh
    let y : D.Domain := ⟨x, H.property.transitive_l Z xh⟩
    obtain_dep ⟨T, i, tc, it, f, inj⟩ := (hh y).mp xh
    have th : D.mem T H := (hh T).mpr (ZF.hmem_of_subset_l J W reg.isLimitOrdinal
      tc.1 (fun _ h => h) it ⟨f, inj⟩)
    have ih := ZF.h_ordinal_l J W reg.isLimitOrdinal hh it
    have gh := ZFC.h_function_l (dj_core_zfc_l C hw) ho reg wt hh th
      (F := f) ⟨inj.1.1, inj.1.2.1, fun z zt => (inj.1.2.2 z zt).imp fun j h =>
        ⟨ZF.h_transitive_l J W hh i ih j h.1, h.2⟩⟩
    let T' : L.Domain := ⟨T.val, inL _ th⟩
    let i' : L.Domain := ⟨i.val, inL _ ih⟩
    let f' : L.Domain := ⟨f.val, inL _ gh⟩
    let z : L.Domain := ⟨x, inL _ xh⟩
    have tr : L.TransitiveSet T' := fun j jt v vj =>
      tc.1 ⟨j.val, T.property.transitive_l Z jt⟩ jt
        ⟨v.val, (T.property.transitive_l Z jt).transitive_l Z vj⟩ vj
    have iu : L.mem i' u := show M.mem i.val u.val from ut.symm ▸ (show M.mem i.val t.val from it)
    have ff := (inner_injection_iff Z T' i' f').mpr (KP.kp_injection_image_l l k e im.inj im.full inj)
    exact (ha z).mpr (ZF.hmem_of_transitive_l P V tr tc.2.1 iu ⟨f', ff⟩)
  · intro xa
    let z : L.Domain := ⟨x, l_transitive_l (ZF.models_kpi_l Z) A.property xa⟩
    obtain_dep ⟨T, i, tc, iu, f, inj⟩ := (ha z).mp xa
    have it : M.mem i.val t.val := ut ▸ (show M.mem i.val u.val from iu)
    have tr : M.TransitiveSet T.val := by
      intro j jt v vj
      have lj := l_transitive_l (ZF.models_kpi_l Z) T.property jt
      exact tc.1 ⟨j, lj⟩ jt ⟨v, l_transitive_l (ZF.models_kpi_l Z) lj vj⟩ vj
    exact (dj_region_l Z hw hh x).mpr ⟨T.val, i.val, it, tr, tc.2.1,
      dj_core_of_single_l Z (.inl T.property), f.val, dj_core_of_single_l Z (.inl f.property),
      (inner_injection_iff Z T i f).mp inj⟩

end

end InfinitaryCombinatorics.DoddJensen
