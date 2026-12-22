import Formalizations.UniversalNull.JointLabel

/-! Turn a positive charge on the completion into directed votes on the original labels, without assuming the label order is itself a Boolean algebra. -/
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
open Forest Insertion BooleanZF Support
open Samples Samples.Pricing Birth
variable (oc : Cond_order_d M C S C) (hc : M.mem c C) (top : ∀ p, M.mem p C → ent p c S)
    (ro : Regular_d M C S A R z) (voter : State_d pairs A R z U)
    (infima : CompatibleMeets M C S)

include hw oc hc top infima in
theoremₛ order_label_trials (price : OrderPrice_d pairs w C S) :
    ∃ J I H G, LabelTrials_d pairs w C S J I H G := by
  obtain_dep ⟨A,R,z,f,ro,alg,pr⟩ := price
  obtain_dep ⟨J,I,H,F,_,pan,tr,_,pos,_⟩ := representation_in_model Z _ _ _ _ _ hw
    ((boolean_iff Z).mpr alg.toBoolean_d) pr
  obtain_dep ⟨_,_,ff,states⟩ := pan
  obtainₛ Q,powQ := ⟪𝒫(C)⟫
  obtainₛ G,fg,read := ⟪j ∈ J ↦ Y ∈ Q | ∀ p, p ∈ Y ↔ p ∈ C ∧
    ∃ X, rpr_sat_l(C,S,C,p,X) ∧ Samples.vote_sat_l(F,X,j)⟫ using pairs
  case total =>
    intro j _
    obtainₛ Y,cut := ⟪p ∈ C | ∃ X, rpr_sat_l(C,S,C,p,X) ∧ Samples.vote_sat_l(F,X,j)⟫
    exact ⟨Y,cut⟩
  case unique =>
    intro _ _ Y Y' left right
    exact Z.1.eq_of_same_members _ _ fun p => (left p).trans (right p).symm
  case bound => exact fun _ _ _ cut => (powQ _).mpr (fun p hp => ((cut p).mp hp).1)
  refine ⟨J,I,H,G,tr,?_,?_⟩
  · intro j hj
    obtain_dep ⟨Y,_,jy⟩ := fg.2.2 _ hj
    obtain_dep ⟨U,_,ju⟩ := ff.2.2 _ hj
    have voter := states _ _ ju
    have cut := ((read _ _).mp jy).2
    have sub : M.MemberSubset Y C := fun p hp => ((cut p).mp hp).1
    have see p (hp : M.mem p Y) : ∃ X, Rpr_d C S C p X ∧ M.mem X U := by
      obtain_dep ⟨_,X,px,T,jt,xt⟩ := (cut p).mp hp
      exact ⟨X,px,ff.1.2 _ _ _ jt ju ▸ xt⟩
    refine ⟨Y,⟨sub,fun h => proper Z (sub C h) rfl,?_,?_⟩,?_⟩
    · obtain_dep ⟨a,au⟩ := voter.1.2.2.1
      obtain_dep ⟨X,cx⟩ := ropen_condition_l zf oc hc (proper Z hc)
      have xu := voter.2.1 a au X ((ro.1 X).mpr cx.1) ((ro.2.2 _ _).mpr
        ⟨voter.1.1 _ au,(ro.1 X).mpr cx.1,by
          intro r ra
          have hr := ((ro.1 _).mp (voter.1.1 _ au)).1 r ra
          exact cx.1.2.1 c r hc ⟨hr.1,hr.2,top _ hr.1⟩ cx.2.1⟩)
      exact ⟨c,(cut _).mpr ⟨hc,X,cx,U,ju,xu⟩⟩
    · intro x hx y hy
      obtain_dep ⟨p,xp,pu⟩ := see x hx
      obtain_dep ⟨q,yq,qu⟩ := see y hy
      obtain_dep ⟨d,a,hd,dx,dy,da,au⟩ := joint_label Z oc ro voter infima xp yq pu qu
      exact ⟨d,(cut _).mpr ⟨hd,a,da,U,ju,au⟩,dx,dy⟩
    intro p _
    exact ⟨fun ⟨W,jw,pw⟩ => fg.1.2 _ _ _ jw jy ▸ pw,fun py => ⟨Y,jy,py⟩⟩
  intro p hp
  obtain_dep ⟨X,px⟩ := ropen_condition_l zf oc hp (proper Z hp)
  obtain_dep ⟨n,hn,fr⟩ := pos X ((ro.1 _).mpr px.1) (fun eq => ro.2.1 p (eq ▸ px.2.1))
  refine ⟨n,hn,frequency_mono Z tr ?_ fr⟩
  intro j hj hit
  obtain_dep ⟨Y,_,jy⟩ := fg.2.2 _ hj
  exact ⟨Y,jy,(((read _ _).mp jy).2 p).mpr ⟨hp,X,px,hit⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
