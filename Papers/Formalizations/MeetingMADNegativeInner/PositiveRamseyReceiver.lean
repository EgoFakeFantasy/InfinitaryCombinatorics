import Formalizations.MeetingMADNegativeInner.PositiveColorCuts

/-! The positive sparse-thinning receiver yields native pair Ramsey. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate HomPair_d / homPair_m (R X) in M :=
  ⟪(∀ x ∈ X, ∀ y ∈ X, x ∈ y → entry_sat_l(x,y,R)) ∨
    (∀ x ∈ X, ∀ y ∈ X, x ∈ y → ¬ entry_sat_l(x,y,R))⟫

variable (M : Structure.{u}) in
set_predicate Sparse_d / sparse_m (f X) in M :=
  ⟪∀ x ∈ X, ∀ y ∈ X, x ∈ y → ∀ t, entry_sat_l(x,t,f) → t ∈ y⟫

variable (M : Structure.{u}) in
set_predicate GoodColor_d / goodColor_m (V R f i) in M :=
  ⟪∀ t, entry_sat_l(i,t,f) → ∀ y ∈ V, t ∈ y → entry_sat_l(i,y,R)⟫

variable {w A X R : M.Domain}

/-- Given a genuine model-internal positive sparse selector, the
remaining Ramsey proof is actual and contains no additional choice
or large-cardinal hypothesis. -/
theoremₛ positive_ramsey_of_sparse (hw : M.IsOmega w)
    (fam : MadFamily_d pairs w A)
    (sparse : ∀ V f, Positive_d pairs w A V → M.IsSetFunctionFromTo pairs f w w →
      ∃ H, Positive_d pairs w A H ∧ M.MemberSubset H V ∧ Sparse_d M f H)
    (pos : Positive_d pairs w A X) :
    ∃ Y, Positive_d pairs w A Y ∧ M.MemberSubset Y X ∧ HomPair_d M R Y := by
  obtain_dep ⟨V,f,vp,vx,fn,cut⟩ := positive_color_cutoffs Z hw fam pos (R := R)
  obtain_dep ⟨H,hp,hv,gap⟩ := sparse V f vp fn
  obtainₛ D,yes := ⟪i ∈ H | GoodColor_d(V,R,f,i)⟫
  obtainₛ E,no := ⟪i ∈ H | ¬ goodColor_sat_l(V,R,f,i)⟫
  have dh : M.MemberSubset D H := fun i hi => ((yes i).mp hi).1
  have eh : M.MemberSubset E H := fun i hi => ((no i).mp hi).1
  have union i : M.mem i H ↔ M.mem i D ∨ M.mem i E := by
    refine ⟨fun hi => (Classical.em (GoodColor_d M V R f i)).elim
      (fun h => Or.inl ((yes i).mpr ⟨hi,h⟩)) (fun h => Or.inr ((no i).mpr ⟨hi,h⟩)),
      fun h => h.elim (dh i) (eh i)⟩
  rcases positive_partition Z hw hp dh eh union with dp | ep
  · refine ⟨D,dp,fun i hi => vx i (hv i (dh i hi)),Or.inl ?_⟩
    intro x xd y yd xy
    obtain_dep ⟨t,_,xt⟩ := fn.2.2 x (hp.1 x (dh x xd))
    exact ((yes x).mp xd).2 t xt y (hv y (dh y yd)) (gap x (dh x xd) y (dh y yd) xy t xt)
  refine ⟨E,ep,fun i hi => vx i (hv i (eh i hi)),Or.inr ?_⟩
  intro x xe y ye xy
  obtain_dep ⟨t,_,xt⟩ := fn.2.2 x (hp.1 x (eh x xe))
  rcases cut x t xt with h | h
  · apply False.elim
    apply ((no x).mp xe).2
    intro u xu z zv uz
    exact h z zv (fn.1.2 x u t xu xt ▸ uz)
  exact h y (hv y (eh y ye)) (gap x (eh x xe) y (eh y ye) xy t xt)

#print axioms positive_ramsey_of_sparse
end Formalizations.MeetingMADNegativeInner
