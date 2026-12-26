import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CorePredicateSeed
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CorePredicateRegion
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSuccessorRegion

/-! # The two local presentations of a successor region of K

Work in an arbitrary model. For an uncountable cardinal of K, a single
binary predicate on the cardinal gives the entire successor region, or
one iterable stage with critical point the successor contains that region.
The indexing cardinal and successor in this file are both computed in K.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal

section
variable (p : M.Models KP)

set_predicate BinaryOn / binaryOn_m (R a) in M using (kp_pair_l p) :=
  ⟪Formula.satisfies_isRelation_iff(R) ∧
    ∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,R) → x ∈ a ∧ y ∈ a⟫

set_predicate CoreAlternatives / coreAlternatives_m (w a t H) in M using p, (kp_pair_l p) :=
  ⟪(∃ R, BinaryOn(R,a) ∧ Dj_core_d(w,R) ∧ Ja_value_d(R,t,H)) ∨
    ∃ Y U, Dj_core_d(w,Y) ∧ Dj_core_d(w,U) ∧ Dj_iterable_d(t,Y,U) ∧ H ⊆ Y⟫

end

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

/-- Transport a binary relation, with its carrier enlarged along a subset.
Reflection of *both* coordinates is needed for the forward inclusion. -/
theoremₛ coreRelation_on {R q : D.Domain} (rel : D.IsSetRelationOn J R q)
    (sub : D.MemberSubset q a) : M.IsSetRelationOn I R.val a.val := by
  have im := dj_core_inner_l Z w
  constructor
  · intro p pr
    obtain_dep ⟨x, y, pair⟩ := rel.1 ⟨p, R.property.transitive_l Z pr⟩ pr
    exact ⟨x.val, y.val, image_kpair_l (M := D) (N := M) e im.full pair⟩
  · intro x y xy
    obtain_dep ⟨u, v, rfl, rfl, uv⟩ := KP.kp_edge_reflect_l l k e im.inj im.full rel.1 xy
    exact ⟨sub _ (rel.2 u v uv).1, sub _ (rel.2 u v uv).2⟩

/-- In the bounded case, number the transitive seed in K. Its cardinal
is at most a, even if the original ordinal bound is strictly greater
than a. Keep this smaller carrier for Mostowski recovery. -/
theoremₛ predicate_on_cardinal {i T : M.Domain}
    (ca : D.IsCardinal J a) (ht : D.IsHartogsNumber J t a)
    (it : M.mem i t.val) (seed : Dj_local_seed_d k w i t.val T) :
    ∃ R, Dj_local_pred_d k w a.val t.val R := by
  let u : D.Domain := ⟨T, seed.2.1.1⟩
  let b : D.Domain := ⟨i, t.property.transitive_l Z it⟩
  obtain_dep ⟨q, cq, f, bij⟩ := ZFC.cardinal_rep_l J (dj_core_zfc_l C hw) u
  obtain_dep ⟨_, inj⟩ := dj_small_core_l Z hw (a := u) (d := b) seed.2.1
  obtain_dep ⟨_, ba⟩ := (ht.2 b (ht.1.mem (show D.mem b t from it))).mp it
  obtain_dep ⟨_, qb⟩ := ZF.exists_compositionInjection W J bij.1 inj
  have sub : D.MemberSubset q a := by
    rcases cq.eq_or_mem_of_cardinalLessOrEqual W J ca
        (ZF.exists_compositionInjection W J qb ba) with eq | lt
    · exact eq ▸ (show D.MemberSubset q q from fun _ h => h)
    · exact ca.1.transitive _ lt
  have tr : D.TransitiveSet u := fun x xt y yx => seed.1 x.val xt y.val yx
  obtain_dep ⟨R, rel, iso⟩ := wc_pullback_l W tr bij
  have im := dj_core_inner_l Z w
  have oq := (KP.kp_ord_image_l l k e im.inj im.full).mp cq.1
  have code := wc_image_l W.1 Z.1 e im.inj im.full iso
  obtain_dep ⟨A, tc, all⟩ := seed.2.2
  exact ⟨R.val, coreRelation_on C hw rel sub, R.property, fun x hx =>
    ja_relation_seed_l Z oq (coreRelation_on C hw rel (fun _ h => h)) code tc.2.1 (all x hx)⟩

/-- A common structure for all objects in the hereditary region. -/
theoremₛ alternatives_of_region (wa : M.mem w a.val)
    (ca : D.IsCardinal J a) (ht : D.IsHartogsNumber J t a) (hh : H_d J t H) :
    CoreAlternatives k w a.val t.val H.val := by
  have inf : D.IsInfiniteCardinal J o a :=
    ⟨ca, ZF.exists_inclusionInjection W J (ca.1.transitive o wa)⟩
  have reg := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) (dj_core_omega_l Z hw) inf ht
  have at' := (ht.2 a ca.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
  have wt : M.mem w t.val := ht.1.transitive a at' o wa
  rcases dj_local_structure_l C hw (t := t) wt reg with ⟨i, T, it, seed⟩ | ⟨Y, U, cy, cu, it, cover⟩
  · obtain_dep ⟨R, pred⟩ := predicate_on_cardinal C hw ca ht it seed
    obtain_dep ⟨B, lev⟩ := ja_value_exists_l (ZF.models_kpi_l Z) R t.val
    have slice := pred.level_l C hw (t := t) wt reg.isCardinal at' lev (fun _ h => h)
    have eq := Z.1.eq_of_same_members B H.val fun x => (slice x).trans (dj_region_l Z hw hh x).symm
    exact .inl ⟨R, pred.1, pred.2.1, eq ▸ lev⟩
  · exact .inr ⟨Y, U, cy, cu, it, fun x xh => cover x ((dj_region_l Z hw hh x).mp xh)⟩

end InfinitaryCombinatorics.DoddJensen
