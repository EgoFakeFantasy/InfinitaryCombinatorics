import Formalizations.UniversalNull.FreeRandom
import Formalizations.UniversalNull.SpanCore
import Formalizations.UniversalNull.RectangleProjection
import Formalizations.UniversalNull.MarkedRows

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
open Samples Samples.Pricing
variable (stage : RandomStage_d pairs w P e J d X Y z A T t N C K c f D V F U L Λ Φ)
    (rand : RandomInput.Full_d pairs w P s O)
    (old : Regular_d M s O B R z) (small : BooleanZF.Cba_d pairs B R z)
    (lo : ∀ p, M.mem p a ↔ M.mem p B ∧ p ≠ z)
    (hi : ∀ p, M.mem p b ↔ M.mem p D ∧ p ≠ z)
variable (low : PointMap_d pairs X₀ V₀ a R s k) (up : PointMap_d pairs X₁ V₁ b V C h)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum) (price : OrderPrice_d pairs w e J)
    (oldColumn : ∀ v, M.mem v e → ∀ x, ent v x I → ∃ y, ent x y h ∧ ent v y Φ)
    (marks : ∀ u v, ent u v Ψ → ∃ E i x r y, Clopen_d M w P E ∧ ent u i k ∧
      Rpr_d s O s E i ∧ M.mem x C ∧ KPair_d M x d r ∧
      Spans Z d w E t r (D := e) (V := J) ∧ ent v y h ∧ Rpr_d C K C x y)
    (le : ∀ p q, ent p q V₁ → ent p q W)

include hw py stage rand old small lo hi low up onto oldColumn marks le in
theoremₛ random_plan_over : ∃ H p, LocalPlan_d pairs w X₀ V₀ X₁ V₁ e J I H a R s b V C p k h Φ ∧
    Marked_d M W H Ψ := by
  obtain_dep ⟨oa,hs,high,ob,hc,roof,k',l',book₀,G,F',p,N',book,ck,cl,tab,hom,_,map,rect,pg,
    sec,col,choose⟩ := free_random Z hw py stage rand old small lo hi enum onto
  obtain_dep ⟨ord,_,_,sm,_,names,_,step,big,_,_,_,_,_,_,ro,alg,_,_,_,_,_,read⟩ := stage
  have dk := ((point_map_iff Z oa high).mp low).2
  have dh := ((point_map_iff Z ob roof).mp up).2
  obtain_dep ⟨H,rows⟩ := projection_rows Z dh dk (f := p)
  have plan : LocalPlan_d pairs w X₀ V₀ X₁ V₁ e J I H a R s b V C p k h Φ := by
    refine ⟨oa,hs,high,ob,hc,roof,pg,low,up,rows,?_,choose⟩
    intro v hv x vx
    obtain_dep ⟨y,xy,vy⟩ := oldColumn _ hv _ vx
    obtain_dep ⟨_,i,vi,iy⟩ := (read _ _).mp vy
    have nz : i ≠ z := fun eq => sm.2.1 _ (eq ▸ vi.2.1)
    exact ⟨y,xy,vy,rectangle_projection Z small alg lo hi hs high rect pg sec col
      iy nz (dh.domain _ _ xy).2.1⟩
  refine ⟨H,p,plan,marked_local Z plan sec ?_ le⟩
  intro u v uv
  obtain_dep ⟨E,i,x,r,y,ce,ui,ei,hx,xr,sp,vy,xy⟩ := marks _ _ uv
  have ia := (dk.domain _ _ ui).2.1
  obtain_dep ⟨Y',_,iY⟩ := hom.function.2.2 _ ((lo _).mp ia).1
  have rep := span_core Z hw py ord big names step enum onto ce ck xr hx sp ro book cl
    rand tab hom.function map ei iY
  exact ⟨i,y,ui,vy,(col _ _).mpr ⟨ia,rep.unique_l zf xy ▸ iY⟩⟩

/- Specialization retaining the priced interface. -/
include hw py stage rand old small lo hi low up onto price oldColumn marks le in
theoremₛ random_plan : ∃ H p, LocalPlan_d pairs w X₀ V₀ X₁ V₁ e J I H a R s b V C p k h Φ ∧
    Marked_d M W H Ψ := by
  exact random_plan_over Z hw py stage rand old small lo hi low up enum onto oldColumn marks le

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
