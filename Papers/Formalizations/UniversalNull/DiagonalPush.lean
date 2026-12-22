import Formalizations.UniversalNull.FibreExtension
import YesMetaZFC.Model.Forcing.Boolean.DensePushExtension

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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
variable (e : M.Domain → (atD Ω).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M D V D Ω t (e x))
    (inj : Function.Injective e)
    (full : ∀ q v, (atD Ω).mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' S' : (atD Ω).Domain}
    (src : ∀ y, (atD Ω).mem y P' ↔ ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ e p = y)
    (op : ∀ p q, (atD Ω).mem (e p) P' → (atD Ω).mem (e q) P' →
        (Entry_d (atD Ω) (e p) (e q) S' ↔ ent p q S))
    (small : Cond_order_d (atD Ω) P' S' P')
variable {Γ : M.Domain → Prop} (gc : Generic_d M C S C Γ)
    (proj : projected M D V f Γ = Ω)
    (hc : M.mem c C) (high : ∀ p, M.mem p C → ent p c S)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)

include Z oc gc hc high in
theoremₛ push_pointed (big : Cond_order_d M X Y X) (map : Dmap_d C S C X Y X F) :
    Generic_d M X Y X (Push_generic_d X Y F Γ) ∧
      Pull_generic_d M F (Push_generic_d X Y F Γ) = Γ := by
  obtain_dep ⟨a,ca⟩ := map.total c hc (proper Z hc)
  have ha := (map.domain _ _ ca).2
  have localMap : Dmap_at_d C S C X Y X F a :=
    ⟨map.regular_l big,map.functional,fun p x px => ⟨(map.domain _ _ px).2.1,
      (map.domain _ _ px).2.2,map.mono _ _ _ _ px ca (high _ (map.domain _ _ px).1.1)⟩,
      fun q qa => map.dense _ qa.1 qa.2.1⟩
  exact ⟨localMap.push_generic_l zf big ha.1 gc,map.pull_push_l zf oc big gc⟩

include od pr gc in
theoremₛ first_diagonal (step : Two_step_d M D V D b A T W X Y)
    (big : Cond_order_d M X Y X)
    (rule : ∀ p x, ent p x F ↔ M.mem p C ∧
      ∃ i t, ent p i f ∧ Check_d M b p t ∧ KPair_d M x i t)
    (map : Dmap_d C S C X Y X F) :
    First_generic_d M D V (Push_generic_d X Y F Γ) = projected M D V f Γ := by
  funext i
  apply propext
  constructor
  · rintro ⟨hi,x,j,t,⟨hx,p,y,gp,py,yx⟩,xt,ji⟩
    obtain_dep ⟨_,k,s,pk,_,ys⟩ := (rule _ _).mp py
    have kj := ((two_step_le_l step (map.domain _ _ py).2.1 hx ys xt).mp yx).1
    have hj := ((two_step_mem_l step xt).mp hx).2.1.1
    exact ⟨hi,p,k,gp,pk,od.trans _ _ _ kj.1 hj hi kj.2.2 ji⟩
  rintro ⟨hi,p,j,gp,pj,ji⟩
  obtain_dep ⟨x,px⟩ := map.total _ (gc.proper _ gp).1 (gc.proper _ gp).2
  obtain_dep ⟨_,k,t,pk,_,xt⟩ := (rule _ _).mp px
  obtain rfl := pr.1.1.2 _ _ _ pk pj
  have hx := (map.domain _ _ px).2.1
  exact ⟨hi,x,k,t,⟨hx,p,x,gp,px,big.refl _ hx⟩,xt,ji⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
