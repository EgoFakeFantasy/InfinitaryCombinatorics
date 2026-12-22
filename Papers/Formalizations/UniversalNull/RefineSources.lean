import Formalizations.UniversalNull.ProjectionAvoid

/-! Refine a two-source rectangle to an early event in a directed union. -/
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

variable {Δ Θ Φ Ψ Γ Λ : M.Domain}
    (ob : Cond_order_d M B R B) (oc : Cond_order_d M C S C)
    (od : Cond_order_d M D V D)
    (first : ProjectSection_d pairs B R C S f Δ) (second : ProjectSection_d pairs B R D V g Θ)

/- Project a common refinement back to the left source. -/
include oc first in
theoremₛ common_in_source (hl : M.mem l B) (iu : ent i u Δ) (jv : ent j v Δ)
    (lu : ent l u R) (lv : ent l v R) :
    ∃ a d, ent a d Δ ∧ ent l d R ∧ ent d u R ∧ ent d v R := by
  obtain_dep ⟨a,ha,la⟩ := first.1.1.2.2 _ hl
  obtain_dep ⟨d,_,ad⟩ := first.2.1.2.2 _ ha
  have send := first.2.2.2
  have da := first.2.2.1 _ _ ad
  exact ⟨a,d,ad,(send _ _ _ _ la ad).mpr (oc.refl _ ha),
    (send _ _ _ _ da iu).mpr ((send _ _ _ _ la iu).mp lu),
    (send _ _ _ _ da jv).mpr ((send _ _ _ _ la jv).mp lv)⟩

/- A dense family from the base may be used inside the second column. -/
include od second in
theoremₛ refine_second (hl : M.mem l B) (jv : ent j v Θ) (lv : ent l v R)
    {S₀ : M.Domain → Prop} (dense : ∀ s, M.mem s D → ∃ r, M.mem r D ∧ ent r s V ∧ S₀ r) :
    ∃ l' r, M.mem l' B ∧ ent l' l R ∧ ent l' r g ∧ ent r j V ∧ S₀ r := by
  obtain_dep ⟨s,hs,ls⟩ := second.1.1.2.2 _ hl
  obtain_dep ⟨r,hr,rs,ok⟩ := dense _ hs
  obtain_dep ⟨l',hl',ll,lr⟩ := second.1.2.2.2 _ _ ls _ hr rs
  exact ⟨l',r,hl',ll,lr,od.trans _ _ _ hr hs (second.2.1.input_mem_of_pairMember jv) rs
    ((second.2.2.2 _ _ _ _ ls jv).mp lv),ok⟩

include ob od second in
theoremₛ limit_rectangle
    (refine : ∀ i u s, ent i u Δ → M.mem s D →
      ∃ r y C' S' h Γ a b, ent r s V ∧ ent r y Θ ∧ Cond_order_d M C' S' C' ∧
        ProjectSection_d pairs B R C' S' h Γ ∧ M.mem Γ E ∧ ent a u Γ ∧ ent b y Γ)
    (rect : HasRectangle_d M B R Δ Θ p) :
    ∃ Γ a d, M.mem Γ E ∧ ent a d Γ ∧ ent d p R := by
  obtain_dep ⟨i,j,u,v,l,iu,jv,hl,lu,lv,all⟩ := rect
  obtain_dep ⟨s,hs,ls⟩ := second.1.1.2.2 _ hl
  obtain_dep ⟨r,y,C',S',h,Γ,a,b,rs,ry,oc',leg,ge,au,by'⟩ := refine i u s iu hs
  have hr := second.2.1.input_mem_of_pairMember ry
  obtain_dep ⟨l',hl',ll,lr⟩ := second.1.2.2.2 _ _ ls _ hr rs
  have lu' := ob.trans _ _ _ hl' hl (leg.2.1.output_mem_of_pairMember au) ll lu
  have ly := (second.2.2.2 _ _ _ _ lr ry).mpr (od.refl r hr)
  obtain_dep ⟨q,d,qd,_,du,dy⟩ := common_in_source Z oc' leg hl' au by' lu' ly
  have sj := (second.2.2.2 _ _ _ _ ls jv).mp lv
  have yv := (second.2.2.2 _ _ _ _ (second.2.2.1 _ _ ry) jv).mpr
    (od.trans _ _ _ hr hs (second.2.1.input_mem_of_pairMember jv) rs sj)
  have hd := leg.2.1.output_mem_of_pairMember qd
  exact ⟨Γ,q,d,ge,qd,all _ hd du (ob.trans _ _ _ hd (second.2.1.output_mem_of_pairMember ry)
    (second.2.1.output_mem_of_pairMember jv) dy yv)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
