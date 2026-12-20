import InfinitaryCombinatorics.InnerModel.Spectrum.LeastCut
import YesMetaZFC.SetTheory.Filter.Pushforward

/-! # Projecting an ultrafilter along a partial function

The function is defined on a large set. Retract onto that set and
use the existing pushforward. When pulling comparisons back, intersect
with the original domain to remove all dependence on the retraction.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

def Projects (I : kpair_convention_l.Interpretation M) (b U V : M.Domain) : Prop :=
  ∀ T, M.mem T V → ∃ A, M.mem A U ∧ ∀ i, M.mem i A →
    ∃ r, M.mem r T ∧ M.PairMember I i r b

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {X D R b U V a μ l : M.Domain}

theoremₛ imageUltra (ultra : Maximal_d X U) (du : M.mem D U)
    (bn : M.IsSetFunctionFromTo I b D R) :
    ∃ V, Maximal_d R V ∧ Projects I b U V := by
  obtain_dep ⟨i, id⟩ := ultra.2.1 D du
  obtain_dep ⟨e, en, edge⟩ := fn0_identity_l K D
  have inj : M.IsSetInjectionFromTo I e D X :=
    ⟨(fn0_function_l K en).mono_target_l I (ultra.1.1 D du),
      fun x y z xz yz => ((edge x z).mp xz).2.trans ((edge y z).mp yz).2.symm⟩
  obtain_dep ⟨p, pn, back⟩ := ZF.injection_retract_l I Z inj (fun _ m => m) id
  obtainₛ q, qn, graph := ⟪b ∘ p⟫ via pn, bn
  obtain_dep ⟨V, push, large⟩ := fi_push_ultra_l I Z qn ultra
  refine ⟨V, large, ?_⟩
  intro T tv
  obtain_dep ⟨_, B, bu, pre⟩ := (push T).mp tv
  obtain_dep ⟨A, au, ad, ab⟩ := ultra.1.2.2.2 D B du bu
  refine ⟨A, au, ?_⟩
  intro j ja
  obtain_dep ⟨r, rt, jr⟩ := (pre j).mp (ab j ja)
  obtain_dep ⟨_, x, jx, xr⟩ := (graph j r).mp jr
  have jj := back j j ((edge j j).mpr ⟨ad j ja, rfl⟩)
  exact ⟨r, rt, pn.1.2 j x j jx jj ▸ xr⟩

theoremₛ imageSees (ultra : Maximal_d X U) (image : Maximal_d R V)
    (proj : Projects I b U V) (lab : M.IsSetFunction I a)
    (res : M.IsRestrictionOf I b a D) (sees : Sees I μ a U)
    (edge : ∀ i r, M.PairMember I i r l ↔ M.mem i R ∧ i = r) :
    Sees I μ l V := by
  intro ξ xm
  obtainₛ B, sep := ⟪r ∈ R | ξ ∈ r⟫ via Z
  have bv : M.mem B V := by
    refine Classical.byContradiction fun miss => ?_
    obtain_dep ⟨T, tv, out⟩ := alternative C image (B := B) (fun r m => ((sep r).mp m).1) miss
    obtain_dep ⟨A, au, pick⟩ := proj T tv
    obtain_dep ⟨Y, yu, high⟩ := sees ξ xm
    obtain_dep ⟨H, hu, ha, hy⟩ := ultra.1.2.2.2 A Y au yu
    obtain_dep ⟨i, m⟩ := ultra.2.1 H hu
    obtain_dep ⟨r, rt, ir⟩ := pick i (ha i m)
    obtain_dep ⟨s, is', xs⟩ := high i (hy i m)
    have eq := lab.2 i s r is' ((res.2 i r).mp ir).2
    exact out r rt ((sep r).mpr ⟨image.1.1 T tv r rt, eq ▸ xs⟩)
  refine ⟨B, bv, ?_⟩
  intro r rb
  obtain_dep ⟨rr, xr⟩ := (sep r).mp rb
  exact ⟨r, (edge r r).mpr ⟨rr, rfl⟩, xr⟩

end InfinitaryCombinatorics.DoddJensen.Spectrum
