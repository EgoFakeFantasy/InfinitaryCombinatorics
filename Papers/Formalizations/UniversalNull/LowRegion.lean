import Formalizations.UniversalNull.LawCuts
import Formalizations.UniversalNull.CutCompact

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

variable (ma : Law_d pairs w P μ) (mb : Law_d pairs w P ν)
    (cc : Cuts_d M w P C)

include hw py ma cc in
theoremₛ region_upper (hr : val r) (hu : Region_d M C μ r U) (ut : ent U t μ) : ValueLE_d M t r := by
  obtainₛ F,cut := ⟪K ∈ C | Laws.short_sat_l(μ,r,K)⟫
  have union : M.IsUnionOf U F := by
    intro x
    rw [hu x]
    exact ⟨fun ⟨K,kc,sm,xk⟩ => ⟨K,(cut _).mpr ⟨kc,sm⟩,xk⟩,
      fun ⟨K,kf,xk⟩ => ⟨K,((cut _).mp kf).1,((cut _).mp kf).2,xk⟩⟩
  by_cases empty : ¬ ∃ K, M.mem K F
  · exact lower_zero Z hw (price Z ma ut) hr (diffuse Z ma ut (by
      intro x xu
      obtain ⟨K,kf,_⟩ := (union _).mp xu
      exact (empty ⟨K,kf⟩).elim))
  have count : card F w := CantorMass.trans Z (CantorMass.inc Z
    (fun _ e => ((cut _).mp e).1)) (countable_cuts Z hw py cc)
  refine continuous Z ma count ⟨Classical.byContradiction empty,?_⟩ union ut hr ?_
  · intro K kf L lf
    rcases chain Z hw ((cc _).mp ((cut _).mp kf).1) ((cc _).mp ((cut _).mp lf).1) with le|le
    · exact ⟨L,lf,le,fun _ e => e⟩
    exact ⟨K,kf,fun _ e => e,le⟩
  intro K kf
  obtain ⟨_,s,ks,lt⟩ := (cut _).mp kf
  exact ⟨s,ks,comparison Z hw (price Z ma ks) hr lt⟩

include hw py ma cc in
theoremₛ large_family (hr : val r) :
    ∃ F, card F w ∧ Rising_d M F ∧
      ∀ Y, M.mem Y F ↔ ∃ K, M.mem K C ∧ ¬ Short_d M μ r K ∧ Minus_d M P K Y := by
  obtainₛ G,cut := ⟪K ∈ C | ¬ Laws.short_sat_l(μ,r,K)⟫
  have size : card G w := CantorMass.trans Z (CantorMass.inc Z (fun _ e => ((cut _).mp e).1))
    (countable_cuts Z hw py cc)
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ f,ff,read := ⟪K ∈ G ↦ Y ∈ Q | Laws.minus_sat_l(P,K,Y)⟫ using pairs
  case total =>
    intro K _
    obtainₛ Y,cy := ⟪y ∈ P | y ∉ K⟫
    exact ⟨Y,cy⟩
  case unique => exact fun _ _ _ _ e f => Z.1.eq_of_same_members _ _ fun x => (e _).trans (f _).symm
  case bound => exact fun _ _ _ c => (pq _).mpr fun x h => ((c x).mp h).1
  obtainₛ F,ran := ⟪ranₛ(f)⟫
  have pg : M.mem P G := (cut _).mpr ⟨full_cut hw cc,by
    rintro ⟨s,ps,lt⟩
    exact lt (normalized Z ma ps hr)⟩
  obtain ⟨Y,_,py'⟩ := ff.2.2 _ pg
  refine ⟨F,CantorMass.trans Z (family_size Z ff ran) size,⟨⟨Y,(ran _).mpr ⟨P,py'⟩⟩,?_⟩,?_⟩
  · intro X xf V vf
    obtain ⟨K,kx⟩ := (ran X).mp xf
    obtain ⟨L,lv⟩ := (ran V).mp vf
    obtain ⟨kg,a⟩ := (read _ _).mp kx
    obtain ⟨lg,b⟩ := (read _ _).mp lv
    rcases chain Z hw ((cc _).mp ((cut _).mp kg).1) ((cc _).mp ((cut _).mp lg).1) with h|h
    · exact ⟨X,xf,fun _ e => e,fun x xv => (a _).mpr
        ⟨((b _).mp xv).1,fun e => ((b _).mp xv).2 (h x e)⟩⟩
    exact ⟨V,vf,fun x xx => (b _).mpr
      ⟨((a _).mp xx).1,fun e => ((a _).mp xx).2 (h x e)⟩,fun _ e => e⟩
  intro V
  rw [ran V]
  constructor
  · rintro ⟨K,kv⟩
    obtain ⟨kg,q⟩ := (read _ _).mp kv
    exact ⟨K,((cut _).mp kg).1,((cut _).mp kg).2,q⟩
  rintro ⟨K,kc,nk,q⟩
  exact ⟨K,(read _ _).mpr ⟨(cut _).mpr ⟨kc,nk⟩,q⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
