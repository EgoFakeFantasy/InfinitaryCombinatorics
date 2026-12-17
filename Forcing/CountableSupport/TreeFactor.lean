import ClassicalIteration
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail

/-! Iterating tree orders. The predicate on (ω,S,p) specifies the
space of nodes S as well as the allowed subtree p. Only its behaviour
at p = S is needed to recover the unique top and hence the carrier. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace TreeFactor

variable (H : BinarySchema 1)

set_predicate Accept / accepts_m (ω S p) in M using H :=
  ⟪binary_pred_anchor_l(rowₛ[ω],S,p,ω)⟫

def Full : Prop := ∀ (N : Structure.{u}), N.Models ZFC → ∀ ω, N.IsOmega ω →
  ∃ S, Accept (M := N) H ω S S ∧ ∀ S', Accept (M := N) H ω S' S' → S' = S

variable (hE : Extensional M) in
set_predicate TreeOrder_d / treeOrder_m (ω A T S) in M using hE, H :=
  ⟪binary_pred_anchor_l(rowₛ[ω], S, S, ω) ∧
    (∀ p, p ∈ A ↔ p ⊆ S ∧ binary_pred_anchor_l(rowₛ[ω], S, p, ω)) ∧
    (∀ v ∈ T, ∃ p q, kpair_sat_l(v, p, q)) ∧
    (∀ p q, entry_sat_l(p, q, T) ↔ p ∈ A ∧ q ∈ A ∧ p ⊆ q)⟫

noncomputable def formula : UnarySchema 2 := {
  code := closedₛ .existsE (.conj (Formula.isOmega .newest)
    (treeOrder_m H .newest (.bound 2) (.bound 3) (.bound 1))) }

include Z in
theoremₛ formula_iff (η : Env M 3) :
    Formula.satisfies η (formula H).code.erase ↔
      ∃ ω, M.IsOmega ω ∧ TreeOrder_d (M := M) H ω (η.bound 1) (η.bound 2) (η.bound 0) := by
  simp only [formula, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_isOmega_iff, treeOrder_sat_l H Z.1]
  rfl

include Z in
theoremₛ make (full : Full.{u} H) {ω} (hw : M.IsOmega ω) :
    ∃ A T S, TreeOrder_d (M := M) H ω A T S := by
  obtain_dep ⟨S, top, _⟩ := full M Z ω hw
  obtainₛ A, mem := ⟪p ∈ 𝒫(S) | Accept[H] (ω,S,p)⟫
  obtainₛ T, graph, edge := ⟪p,q ∈ A | p ⊆ q⟫ using pairs
  exact ⟨A, T, S, top, mem, graph.1, edge⟩

theoremₛ description (full : Full.{u} H) : Definable.Description.{u} (formula H) := by
  constructor
  · intro N nz η
    obtainₛ ω, hw := ⟪ωₛ[N]⟫
    obtain_dep ⟨A, T, S, pos⟩ := make nz H full hw
    exact ⟨T, A, S, (formula_iff nz H _).mpr ⟨ω, hw, pos⟩⟩
  intro N nz η η' h h'
  obtain_dep ⟨ω, hw, top, mem, graph, edge⟩ := (formula_iff nz H η).mp h
  obtain_dep ⟨w, hw', top', mem', graph', edge'⟩ := (formula_iff nz H η').mp h'
  have same := Structure.IsOmega.eq_l nz.1 hw hw'
  subst w
  obtain_dep ⟨S, _, uniq⟩ := full N nz ω hw
  have st := (uniq _ top).trans (uniq _ top').symm
  rw [st] at mem
  have ac := nz.1.eq_of_same_members _ _ (fun p => (mem p).trans (mem' p).symm)
  rw [ac] at edge
  exact ⟨entry_ext_l N nz.1 graph graph' (fun p q => (edge p q).trans (edge' p q).symm), ac, st⟩

theoremₛ ordered (full : Full.{u} H) : Definable.Ordered.{u} (formula H) := by
  refine ⟨(description H full).defines, ?_⟩
  intro N nz η h
  obtain_dep ⟨ω, _, top, mem, _, edge⟩ := (formula_iff nz H η).mp h
  have ht := (mem (η.bound 0)).mpr ⟨fun _ h => h, top⟩
  refine ⟨⟨fun p hp => (edge p p).mpr ⟨hp, hp, fun _ h => h⟩, ?_⟩, ht,
    fun p hp => (edge p _).mpr ⟨hp, ht, ((mem p).mp hp).1⟩⟩
  intro p q r hp _ hr pq qr
  exact (edge p r).mpr ⟨hp, hr, fun x hx =>
    ((edge q r).mp qr).2.2 x (((edge p q).mp pq).2.2 x hx)⟩

end TreeFactor
end InfinitaryCombinatorics.CountableSupport
