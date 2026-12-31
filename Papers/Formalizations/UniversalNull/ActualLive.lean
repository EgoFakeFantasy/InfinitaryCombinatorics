import Formalizations.UniversalNull.AdjointSection
import Formalizations.UniversalNull.RandomStage
import Formalizations.UniversalNull.ActualTable
import Formalizations.UniversalNull.ReadActual
import Formalizations.UniversalNull.CheckedMarks

/-! Every nonzero event of the full two-step completion has a ground positive mark in the given table. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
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
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ o A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (pq : Projection_d pairs B R B₀ R₀ q)
    (sec : Section_d pairs B R B₀ R₀ q Δ)
open Samples Samples.Mesh Samples.Pricing Samples.Average Birth
variable {Q₀ : M.Domain}
    (table₀ : ActualTable_d zf w B₀ R₀ b₀ W₀ t₀ A₀ T₀ K₀ F₀ o E₀ K₃ Q₀ X₀)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X₁)

include Z stage table in
theoremₛ actual_realizations : Realizations Z B R w D V z F X₁ := by
  obtain_dep ⟨u,_,Y,act,_,_,graph,_⟩ := table
  obtain_dep ⟨ord,hb,top,_,_,names,_,step,_,_,_,_,_,_,_,reg,_⟩ := stage
  intro Ω gen
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward _ _ gp hb (top _ (gen.proper _ gp).1)
  obtain_dep ⟨e,ce,ef,ei⟩ := check_map_l ord zf gen gb
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  obtain_dep ⟨v,vu⟩ := name_value_l (R := R) (z := B) (U := Ω) act.1
  obtain_dep ⟨Γ,tr,law⟩ := (read_actual_view Z ord step reg gen va vt e ei ef ce vp act vu).1
  exact ⟨preserves_zfc_l ord Z gen,e,Γ,v,ei,ef,tr,law,graph_reads_at Z ord gen e ei ef ce gb graph vu⟩

include Z onto stage table in
theoremₛ actual_live : Live_d M w D z z X₁ := by
  obtain_dep ⟨u,_,Y,act,_,_,graph,tab⟩ := table
  obtain_dep ⟨ord,hb,top,base,_,names,_,step,_,_,_,_,_,_,_,reg,_⟩ := stage
  intro x hx nz
  obtain_dep ⟨c,cx⟩ := nonempty_open Z reg nz
  obtain_dep ⟨p,s,cp,sw,hp,_⟩ := (step.conditions c).mp (((reg.1 _).mp hx).1 c cx).1
  obtain_dep ⟨Ω,gen,gp⟩ := internal_generic_l ord enum onto hp.1 hp.2.1
  have gb := gen.upward _ _ gp hb (top _ hp.1)
  obtain_dep ⟨e,ce,ef,ei⟩ := check_map_l ord zf gen gb
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  obtain_dep ⟨v,vu⟩ := name_value_l (R := R) (z := B) (U := Ω) act.1
  obtain_dep ⟨s',vs⟩ := name_value_l (R := R) (z := B) (U := Ω)
    (show Name_d M B s from ⟨W,sw,step.closed⟩)
  obtain_dep ⟨K',H',z',g',y,ro,_,data,ym,read,pay⟩ :=
    read_actual_name Z ord step reg gen va vt e ei ef ce vp act vu hx
  have yn : y ≠ z' := fun eq => ro.2.1 _ (eq ▸ (read s').mpr ⟨c,p,s,cx,gp,cp,vs⟩)
  obtain_dep ⟨r,_,yr⟩ := data.1.1.choose_spec.2.2.2 _ ym
  obtain_dep ⟨n,k,nk,i,hi⟩ := (data.1.2.1 _ _ yr).2.2.2 yn
  have pr := (pay _).mpr yr
  obtain_dep ⟨m,hm,rfl⟩ := (ef w _).mp (pr.1.1.input_mem_of_pairMember nk)
  obtain_dep ⟨d,hd,rfl⟩ := (ef w _).mp (pr.1.1.output_mem_of_pairMember nk)
  obtain_dep ⟨l,hl,_⟩ := (ef d _).mp hi
  obtain_dep ⟨L,_,mk,_⟩ := tab _ hx _ hm _ hd
  obtain_dep ⟨q,_,ql⟩ := (graph_reads_at Z ord gen e ei ef ce gb graph vu x hx r pr
    m hm d hd L mk).mpr nk
  exact ⟨m,hm,d,hd,⟨l,hl⟩,L,mk,fun eq => base.2.1 _ (eq ▸ ql)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
