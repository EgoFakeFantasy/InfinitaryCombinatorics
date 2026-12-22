import Formalizations.UniversalNull.ProjectionRows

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
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' Q' S' R' : N₁.Domain}
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
variable (oa : Cond_order_d M A R A) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs A R D V f) {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
    (map : Dmap_d C S C A R A h)
local_alias "accept" => Accepted M f Ω
variable (od : Cond_order_d M D V D) (ou : Cond_order_d M U T U)
    (low : Dmap_d U T U D V D k)
    {Γ : M.Domain → Prop} (gg : Generic_d M U T U Γ)
    (push : ∀ i, Ω i ↔ M.mem i D ∧ ∃ u j, Γ u ∧ ent u j k ∧ ent j i V)
variable (rows : ∀ u x, ent u x H ↔
      ∃ i a j, ent u i k ∧ ent x a h ∧ ent a j f ∧ ent j i V)

include oa pr map od low rows in
theoremₛ closed_projection : ClosedRows_d M U T C S H := by
  have dom u x (ux : ent u x H) : M.mem u U ∧ M.mem x C := by
    obtain_dep ⟨i,a,j,ui,xa,_,_⟩ := (rows _ _).mp ux
    exact ⟨(low.domain _ _ ui).1.1,(map.domain _ _ xa).1.1⟩
  have down u x y (hy : M.mem y C) (yx : ent y x S) (ux : ent u x H) : ent u y H := by
    obtain_dep ⟨i,a,j,ui,xa,aj,ji⟩ := (rows _ _).mp ux
    obtain_dep ⟨b,yb⟩ := map.total _ hy (proper Z hy)
    obtain_dep ⟨m,hm,bm⟩ := pr.1.2.2 _ (map.domain _ _ yb).2.1
    exact (rows _ _).mpr ⟨i,b,m,ui,yb,bm,od.trans _ _ _ hm
      (pr.1.output_mem_of_pairMember aj) (low.domain _ _ ui).2.1
      (pr.2.2.1 _ _ _ _ bm aj (map.mono _ _ _ _ yb xa yx)) ji⟩
  refine ⟨⟨?_,?_,?_,?_⟩,dom,down⟩
  · intro u hu
    obtain_dep ⟨i,ui⟩ := low.total _ hu (proper Z hu)
    obtain_dep ⟨a,ha,ai⟩ := pr.2.1 _ (low.domain _ _ ui).2.1
    obtain_dep ⟨x,b,xb,ba⟩ := map.dense _ ha (proper Z ha)
    obtain_dep ⟨j,hj,bj⟩ := pr.1.2.2 _ (map.domain _ _ xb).2.1
    exact ⟨x,(map.domain _ _ xb).1.1,(rows _ _).mpr ⟨i,b,j,ui,xb,bj,pr.2.2.1 _ _ _ _ bj ai ba⟩⟩
  · intro u _ v hv uv x _ ux
    obtain_dep ⟨i,a,j,ui,xa,aj,ji⟩ := (rows _ _).mp ux
    obtain_dep ⟨n,vn⟩ := low.total _ hv (proper Z hv)
    exact (rows _ _).mpr ⟨n,a,j,vn,xa,aj,od.trans _ _ _ (pr.1.output_mem_of_pairMember aj)
      (low.domain _ _ ui).2.1 (low.domain _ _ vn).2.1 ji (low.mono _ _ _ _ ui vn uv)⟩
  · rintro u _ v _ x _ y _ ux vy ⟨r,rx,ry⟩
    obtain_dep ⟨i,a,j,ui,ra,aj,ji⟩ := (rows _ _).mp (down _ _ r rx.1 rx.2.2 ux)
    obtain_dep ⟨n,b,m,vn,_,_,_⟩ := (rows _ _).mp (down _ _ r rx.1 ry vy)
    have jn := (row_values Z pr map low rows vn ra aj).mp (down _ _ r rx.1 ry vy)
    have hj := pr.1.output_mem_of_pairMember aj
    exact low.compat _ _ _ _ ui vn ⟨j,⟨hj,proper Z hj,ji⟩,jn⟩
  intro E dense x hx
  obtain_dep ⟨a,xa⟩ := map.total _ hx (proper Z hx)
  obtain_dep ⟨j,hj,aj⟩ := pr.1.2.2 _ (map.domain _ _ xa).2.1
  obtain_dep ⟨v,n,vn,nj⟩ := low.dense _ hj (proper Z hj)
  obtain_dep ⟨u,hu,ue,uv⟩ := dense _ (low.domain _ _ vn).1.1
  obtain_dep ⟨i,ui⟩ := low.total _ hu (proper Z hu)
  have hi := (low.domain _ _ ui).2
  have ij := od.trans _ _ _ hi.1 (low.domain _ _ vn).2.1 hj (low.mono _ _ _ _ ui vn uv) nj
  obtain_dep ⟨y,yx,uy⟩ := (projection_tests Z oa pr map od low rows _ _ _ _ _ ui xa aj).mpr
    ⟨i,below_refl_l od hi.1 hi.2,ij⟩
  exact ⟨y,(dom _ _ uy).2,yx,u,hu,ue,uy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
