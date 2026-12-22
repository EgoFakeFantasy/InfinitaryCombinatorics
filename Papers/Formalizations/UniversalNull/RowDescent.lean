import Formalizations.UniversalNull.FibreRows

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
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
variable (ou : Cond_order_d M U T U) (pg : Projection_d pairs U T D V g)
    (nt : Name_d M D t) (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "liveC" => Accepted M f
local_alias "liveU" => Accepted M g
local_alias "sees" => HoldsRow M D V b t
variable (lift : Descends M D V b t U C f H)
variable (ok : ∀ Ω, Generic_d M D V D Ω → FibreRows M D V b t U T g C S f Ω)

include pr gen in
theoremₛ live_lower (hx : liveC Ω x) (gi : Ω i) :
    ∃ y j, ent y x S ∧ ent y j f ∧ Ω j ∧ ent j i V := by
  obtain_dep ⟨k,xk,gk⟩ := hx
  obtain_dep ⟨j,gj,jk,ji⟩ := gen.directed _ _ gk gi
  obtain_dep ⟨y,_,yx,yj⟩ := pr.2.2.2 _ _ xk _ (gen.proper _ gj).1 jk
  exact ⟨y,j,yx,yj,gj,ji⟩

include pr gen pg lift ok in
theoremₛ descend_refine (ux : sees Ω u x) :
    ∃ y, liveC Ω y ∧ ent y x S ∧ ent u y H := by
  obtain ⟨hu,hx⟩ := (ok _ gen).dom _ _ ux
  obtain_dep ⟨i,gi,a⟩ := ux
  obtain_dep ⟨y,j,yx,yj,gj,ji⟩ := live_lower Z pr gen hx gi
  have hy : liveC Ω y := ⟨j,yj,gj⟩
  refine ⟨y,hy,yx,(lift _ _).mpr ⟨live_mem Z pg hu,live_mem Z pr hy,?_⟩⟩
  intro Ξ gg ay
  have g := gg.upward _ _ ((live_at Z pr yj).mp ay) (gen.proper _ gi).1 ji
  exact (ok _ gg).down _ _ _ ay yx ⟨i,g,a⟩

include pr lift ok in
theoremₛ descend_down (ux : ent u x H) (hy : M.mem y C) (yx : ent y x S) : ent u y H := by
  obtain ⟨hu,hx,force⟩ := (lift _ _).mp ux
  exact (lift _ _).mpr ⟨hu,hy,fun _ gs ay =>
    (ok _ gs).down _ _ _ ay yx (force _ gs (live_up Z pr gs ay hx yx))⟩

include od oc pr pg enum onto lift ok in
theoremₛ descend_occurrences : Occurrences_d M U T C S H := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu
    obtain_dep ⟨Ω,gen,au⟩ := live_exists Z od pg enum onto hu
    obtain_dep ⟨x,ux⟩ := (ok _ gen).total _ au
    obtain_dep ⟨y,ay,_,uy⟩ := descend_refine Z pr gen pg lift ok ux
    exact ⟨y,live_mem Z pr ay,uy⟩
  · intro u _ v hv uv x hx ux
    exact (lift _ _).mpr ⟨hv,hx,fun _ gs ax =>
      (ok _ gs).mono _ _ _ hv uv (((lift _ _).mp ux).2.2 _ gs ax)⟩
  · rintro u _ v _ x _ y _ ux vy ⟨r,rx,ry⟩
    obtain_dep ⟨Ω,gen,ar⟩ := live_exists Z od pr enum onto rx.1
    exact (ok _ gen).cmp _ _ r
      (((lift _ _).mp (descend_down Z pr lift ok ux rx.1 rx.2.2)).2.2 _ gen ar)
      (((lift _ _).mp (descend_down Z pr lift ok vy rx.1 ry)).2.2 _ gen ar)
  intro E dense x hx
  obtain_dep ⟨Ω,gen,ax⟩ := live_exists Z od pr enum onto hx
  obtain_dep ⟨y,u,yx,ue,uy⟩ := (ok _ gen).dense _ dense _ ax
  obtain_dep ⟨r,ar,ry,ur⟩ := descend_refine Z pr gen pg lift ok uy
  have hr := live_mem Z pr ar
  exact ⟨r,hr,oc.trans _ _ _ hr (live_mem Z pr ((ok _ gen).dom _ _ uy).2) hx ry yx,u,((lift _ _).mp ur).1,ue,ur⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
