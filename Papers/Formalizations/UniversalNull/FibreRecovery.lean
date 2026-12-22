import Formalizations.UniversalNull.DiagonalPush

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

include od oc pr gen hb top chk inj full src op gc proj hc high enum onto in
theoremₛ fibre_recovery :
    ∃ Ξ, Generic_d (atD Ω) P' S' P' Ξ ∧ ∀ p, Ξ (e p) ↔ Γ p := by
  obtain_dep ⟨A,T,W,X,Y,nm,ct,step,big,pre⟩ := fibre_iteration_pre Z od oc pr hb enum onto
  obtain_dep ⟨F,_,rule,map⟩ := fibre_diagonal Z od pr top nm ct step big
  obtain ⟨push,pull⟩ := push_pointed Z oc gc hc high big map
  have eq := (first_diagonal Z od pr gc step big rule map).trans proj
  clear proj
  subst Ω
  obtain_dep ⟨U,va⟩ := name_value_l (R := V) (z := D) (U := First_generic_d M D V
    (Push_generic_d X Y F Γ)) nm.1
  have ez := preserves_zfc_l od Z gen
  have same : U = P' := by
    apply ez.1.eq_of_same_members
    intro y
    refine (fibre_value Z od gen hb nm e chk va y).trans (Iff.trans ?_ (src y).symm)
    exact ⟨fun ⟨p,j,pj,gj,eq⟩ => ⟨p,pr.1.input_mem_of_pairMember pj,⟨j,pj,gj⟩,eq⟩,
      fun ⟨p,_,⟨j,pj,gj⟩,eq⟩ => ⟨p,j,pj,gj,eq⟩⟩
  subst U
  let G := Push_generic_d X Y F Γ
  let Δ := First_generic_d M D V G
  have order x y (hx : (atD Δ).mem x P') (hy : (atD Δ).mem y P') :
      Entry_d (atD Δ) x y (e S) ↔ Entry_d (atD Δ) x y S' := by
    obtain_dep ⟨p,_,_,rfl⟩ := (src _).mp hx
    obtain_dep ⟨q,_,_,rfl⟩ := (src _).mp hy
    exact (image_entry_iff_l e inj full (KP.exists_pair kp) ez.1 _ _ _).symm.trans
      (op _ _ hx hy).symm
  let Ξ := Second_generic_d M zf D V D Δ G P' (e S)
  have gg : Generic_d (atD Δ) P' S' P' Ξ :=
    (generic_order_l order Ξ).mp (two_step_second_l od zf step big pre push va (chk _ _ ct))
  have recov := two_step_recover_l od zf step big push va (chk _ _ ct)
  refine ⟨Ξ,gg,?_⟩
  intro p
  refine Iff.trans ?_ (Iff.of_eq (congrFun pull p))
  constructor
  · intro gp
    obtain_dep ⟨q,hq,⟨j,qj,gj⟩,eq⟩ := (src _).mp (gg.proper _ gp).1
    obtain rfl := inj eq
    obtain_dep ⟨x,px⟩ := map.total _ hq (proper Z hq)
    obtain_dep ⟨_,k,t,qk,cq,xt⟩ := (rule _ _).mp px
    have gk := pr.1.1.2 _ _ _ qj qk ▸ gj
    exact ⟨x,px,(recov _).mpr ⟨(map.domain _ _ px).2.1,k,t,_,xt,gk,chk _ _ cq,gp⟩⟩
  rintro ⟨x,px,gx⟩
  obtain_dep ⟨_,j,s,y,xs,_,vy,gy⟩ := (recov _).mp gx
  obtain_dep ⟨_,k,t,_,cp,xt⟩ := (rule _ _).mp px
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xs xt
  exact (qval_unique_l (chk _ _ cp) vy).symm ▸ gy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
