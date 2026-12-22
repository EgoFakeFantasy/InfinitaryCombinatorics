import Formalizations.UniversalNull.InputRange
import Formalizations.UniversalNull.RefineSources

/-! Absorb the remaining base column of a positive rectangle into a later input algebra. -/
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
open Forest Insertion Samples
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ G₀ F₀ k₀ D₀ V₀ Φ₀ Ψ₀ I₀ J₀ Δ₄ : M.Domain}
    (bs₀ : BooleanStage_d pairs B₀ R₀)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀)
    (pos : PositivePart_d M D₀ V₀ z I₀ J₀)
    (path : InputPath_d pairs D₀ V₀ z Φ₀ Ψ₀ D V z Φ Ψ Δ g)
    (leg : ProjectSection_d pairs I J I₀ J₀ q Δ₄)
    (res : ∀ i j, ent i j Δ₄ → ent i j g)
variable (grid : Prefix.Bits_d M w L O o e)
variable {α₁ : M.Domain}
open Prefix
variable {Γ Γ₁ π i₁ j₁ k₁ u₂ v₂ : M.Domain}
variable (back : ∀ s i x y, ent s i π → ent i x Φ₀ → ent s y Φ → ent y x q)
variable {Γ₀ x₁ y₁ v₁ : M.Domain}
open Compression
variable {Ξ₀ Ξ₁ Υ Ξ ι : M.Domain}

section
variable (M : Structure.{u})
set_predicate RefinesColumns_d / refinesColumns_m (B R Ξ Δ) in M :=
  ⟪∀ s ∈ B, ∃ Θ ∈ Ξ, (∀ a v, entry_sat_l(a,v,Δ) → ∃ b, entry_sat_l(b,v,Θ)) ∧
    ∃ t r, entry_sat_l(t,r,Θ) ∧ r ∈ B ∧ entry_sat_l(r,s,R)⟫
end

include bs stage part in
theoremₛ refine_to_lift (grow : RefinesColumns_d M B R Ξ Δ)
    (first : ∀ a u, ent a u Δ₄ → InLift_d pairs D V z Φ Ψ Δ u)
    (rect : HasRectangle_d M I J Δ₄ Φ X) :
    ∃ Θ, M.mem Θ Ξ ∧ ∃ d, M.mem d I ∧ ent d X J ∧ InLift_d pairs D V z Φ Ψ Θ d := by
  obtain_dep ⟨a,j,u,v,l,au,jv,hl,lu,lv,low⟩ := rect
  obtain_dep ⟨π,sec⟩ := stage_columns_section Z stage bs part
  obtain_dep ⟨ord,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := stage
  have op := part_order Z alg (fun _ h => h) part
  obtain_dep ⟨l',r,hl',ll,lr,rj,Θ,hΘ,sub,t,tr⟩ := refine_second Z ord sec hl jv lv
    (S₀ := fun r => ∃ Θ, M.mem Θ Ξ ∧ (∀ a v, ent a v Δ → ∃ b, ent b v Θ) ∧ ∃ t, ent t r Θ)
    (by
      intro s hs
      obtain_dep ⟨Θ,hΘ,sub,t,r,tr,hr,rs⟩ := grow s hs
      exact ⟨r,hr,rs,Θ,hΘ,sub,t,tr⟩)
  have hr := sec.1.1.output_mem_of_pairMember lr
  obtain_dep ⟨y,hy,ry⟩ := sec.2.1.2.2 _ hr
  have ly := (sec.2.2.2 _ _ _ _ lr ry).mpr (ord.refl _ hr)
  have yv := (sec.2.2.2 _ _ _ _ (sec.2.2.1 _ _ ry) jv).mpr rj
  have hu := ((part.2 _ _).mp lu).2.1
  have hv := sec.2.1.output_mem_of_pairMember jv
  have mem x (h : M.mem x I) := ((part.1 _).mp h).1
  obtain_dep ⟨d,meet⟩ := alg.meet _ _ (mem _ hu) (mem _ hy)
  have lu' := op.trans _ _ _ hl' hl hu ll lu
  have ld := (meet.2 _ (mem _ hl')).mpr ⟨((part.2 _ _).mp lu').2.2,((part.2 _ _).mp ly).2.2⟩
  have hd := (part.1 d).mpr ⟨meet.1,fun eq => ((part.1 _).mp hl').2
    (alg.order.antisymm _ _ (mem _ hl') alg.bot_mem (eq ▸ ld) (alg.bot_le _ (mem _ hl')))⟩
  obtain ⟨du,dy⟩ := meet_bounds_d pairs alg.order meet
  have dv := op.trans _ _ _ hd hy hv ((part.2 _ _).mpr ⟨hd,hy,dy⟩) yv
  refine ⟨Θ,hΘ,d,hd,low _ hd ((part.2 _ _).mpr ⟨hd,hu,du⟩) dv,?_⟩
  intro N closed cols ev
  exact closed.2.2.1 _ (in_lift_mono Z sub (first a u au) N closed cols ev)
    _ (cols t r y tr ry) d meet

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
