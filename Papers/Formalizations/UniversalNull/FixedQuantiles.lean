import Formalizations.UniversalNull.QuantileReturn

/-! An order-preserving endomorphism with the same probability is the identity on a conull Borel domain. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh
local_alias "val" => UnitReal_d pairs w
local_alias "bor" => Borel_d pairs w P

variable (M : Structure.{u}) in
set_predicate Good_d / good_m (P h D) in M :=
  ⟪∀ x, x ∈ D ↔ x ∈ P ∧ entry_sat_l(x,x,h)⟫

variable (M : Structure.{u}) in
set_predicate Conull_d / conull_m (P μ D) in M :=
  ⟪∃ U, Laws.negligible_sat_l(μ,U) ∧ Laws.minus_sat_l(P,U,D)⟫

variable (ma : Law_d pairs w P μ) (mb : Law_d pairs w P ν)
    (cc : Cuts_d M w P C)
variable (ret : Push_d pairs w P P h μ μ) (ord : Ordered_d M C h)
include hw py ma cc ret ord in
theoremₛ fixed_points : ∃ D, Good_d M P h D ∧ Conull_d M P μ D := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ g,fg,read := ⟪K ∈ C ↦ U ∈ Q | Laws.failure_sat_l(P,h,K,U)⟫ using pairs
  case total =>
    intro K _
    obtainₛ U,cut := ⟪x ∈ P | ∃ y, entry_sat_l(x,y,h) ∧ ¬ (x ∈ K ↔ y ∈ K)⟫
    exact ⟨U,cut⟩
  case unique => exact fun _ _ _ _ e f => Z.1.eq_of_same_members _ _ fun x => (e _).trans (f _).symm
  case bound => exact fun _ _ _ c => (pq _).mpr fun x h => ((c x).mp h).1
  obtainₛ F,ran := ⟪ranₛ(g)⟫
  have cnt := CantorMass.trans Z (family_size Z fg ran) (countable_cuts Z hw py cc)
  obtainₛ U,un := ⟪⋃F⟫
  obtainₛ D,cut := ⟪x ∈ P | x ∉ U⟫
  refine ⟨D,?_,U,small_countable Z hw ma cnt un ?_,cut⟩
  · intro x
    rw [cut x]
    refine ⟨fun h => ⟨h.1,?_⟩,?_⟩
    · obtain ⟨y,yp,xy⟩ := ret.1.2.2 _ h.1
      suffices x = y from by subst y; exact xy
      apply separate Z hw py h.1 yp
      intro K k
      obtain ⟨V,_,kv⟩ := fg.2.2 K ((cc _).mpr k)
      exact Classical.byContradiction fun ne => h.2 ((un _).mpr
        ⟨V,(ran _).mpr ⟨K,kv⟩,(((read _ _).mp kv).2 x).mpr ⟨h.1,y,xy,ne⟩⟩)
    rintro ⟨xp,xx⟩
    refine ⟨xp,?_⟩
    intro xu
    obtain ⟨V,vf,xv⟩ := (un _).mp xu
    obtain ⟨K,kv⟩ := (ran _).mp vf
    obtain ⟨_,y,xy,ne⟩ := (((read _ _).mp kv).2 x).mp xv
    have eq := ret.1.1.2 _ _ _ xy xx
    subst y
    exact ne Iff.rfl
  intro V vf
  obtain ⟨K,kv⟩ := (ran _).mp vf
  obtain ⟨kc,c⟩ := (read _ _).mp kv
  exact failure_zero Z hw ma cc ret ord kc c

include ma in
theoremₛ conull_borel (h : Conull_d M P μ D) : bor D := by
  obtain ⟨U,n,cut⟩ := h
  exact borel_comp Z (small_borel Z ma n) cut

include hw ma in
theoremₛ restrict_conull (con : Conull_d M P μ D) (xr : ent X r μ)
    (int : Cap_d M D X U) : ∃ s, ent U s μ ∧ ValueEq_d M s r := by
  obtain ⟨s,us⟩ := ma.1 U (RandomInput.borel_inter Z hw (conull_borel Z ma con) (borel Z ma xr) int)
  have sub : M.MemberSubset U X := fun _ e => ((int _).mp e).2
  refine ⟨s,us,mono Z hw ma us xr sub,?_⟩
  obtain ⟨V,sm,c⟩ := con
  obtainₛ T,diff := ⟪x ∈ X | x ∉ U⟫
  have tv : M.MemberSubset T V := by
    intro x xt
    obtain ⟨xx,nx⟩ := (diff _).mp xt
    exact Classical.byContradiction fun out => nx ((int _).mpr
      ⟨(c _).mpr ⟨(borel Z ma xr).1 _ xx,out⟩,xx⟩)
  obtain ⟨t,tt,nt⟩ := small_subset Z hw ma sm (borel_minus Z hw (borel Z ma xr) (borel Z ma us) diff) tv
  exact add_null Z hw (price Z ma us) (price Z ma tt) (price Z ma xr)
    (subtract Z ma xr us tt sub diff) nt

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
