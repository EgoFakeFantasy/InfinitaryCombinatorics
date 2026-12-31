import Formalizations.UniversalNull.ResponseFixed
import Formalizations.UniversalNull.Coordinates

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
open Support
variable (alg : BooleanZF.Cba_d pairs D V z)
local_alias "lte" => alg.order.trans
local_alias "reflD" => alg.order.refl
local_alias "nn" => fun x => M.mem x D ∧ x ≠ z
variable {Φ Ψ Λ : M.Domain}

variable (into : ∀ u y, ent u y Φ → M.mem y D)

include alg into hw in
theoremₛ below_limit (H U i : M.Domain) (hx : M.mem x D) (nx : x ≠ z) :
    ∃ Y, (∃ n, M.mem n w ∧ LimitAt_d M w D V z U Φ H i n Y) ∧
      ∃ y, M.mem y D ∧ y ≠ z ∧ ent y x V ∧ ent y Y V := by
  by_cases hit : ∃ y, M.mem y D ∧ y ≠ z ∧ ent y x V ∧ ∃ m, M.mem m w ∧ Response_d M V U Φ H i m y
  · obtain_dep ⟨y,hy,ny,yx,m,hm,ans⟩ := hit
    obtain_dep ⟨Y,lim⟩ := limit_at Z alg into w H U i m
    refine ⟨Y,⟨m,hm,lim⟩,y,hy,ny,yx,lim.2.2 y hy ?_⟩
    intro r hr nr ry _
    exact ⟨r,hr,nr,(reflD) r hr,m,hm,fun _ h => h,response_down Z alg into hy hr ry ans⟩
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨Y,lim⟩ := limit_at Z alg into w H U i o
  exact ⟨Y,⟨o,ho,lim⟩,x,hx,nx,(reflD) x hx,lim.2.2 x hx
    (fun y hy ny yx ans => (hit ⟨y,hy,ny,yx,ans⟩).elim)⟩

variable (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)

include alg into hw big reg in
theoremₛ limit_family (H U i : M.Domain) :
    ∃ E, M.MemberSubset E D ∧
      (∀ x, M.mem x C → ∃ y, Below_d M C S C y x ∧ ∃ Y, M.mem Y E ∧ M.mem y Y) ∧
      (∀ X, M.mem X E → ∀ Y, M.mem Y E → ∃ L, M.mem L E ∧
        M.MemberSubset X L ∧ M.MemberSubset Y L) ∧
      ∀ Y, M.mem Y E → ∃ n, M.mem n w ∧ LimitAt_d M w D V z U Φ H i n Y := by
  obtainₛ E,cut := ⟪Y ∈ D | ∃ n ∈ w, limitAt_sat_l(w,D,V,z,U,Φ,H,i,n,Y)⟫
  refine ⟨E,fun _ h => ((cut _).mp h).1,?_,?_,fun _ h => ((cut _).mp h).2⟩
  · intro x hx
    obtain_dep ⟨L,op,xl,least⟩ := ropen_condition_l zf big hx (proper Z hx)
    have ld := (reg.1 _).mpr op
    have nz : L ≠ z := fun e => reg.2.1 _ (e ▸ xl)
    obtain_dep ⟨Y,⟨n,hn,lim⟩,y,hy,ny,yl,yy⟩ := below_limit Z hw alg into H U i ld nz
    obtain_dep ⟨u,uy⟩ := nonempty_open Z reg ny
    have ul := ((reg.2.2 _ _).mp yl).2.2 _ uy
    have uc := op.1 _ ul
    have pr : Rpr_d C S C x L := ⟨op,xl,least⟩
    obtain_dep ⟨v,vu,vx⟩ := pr.dense_l zf big ul u (below_refl_l big uc.1 uc.2)
    have vy := ((reg.1 y).mp hy).2.1 u v uc.1 vu uy
    exact ⟨v,⟨vu.1,vu.2.1,vx⟩,Y,(cut _).mpr ⟨lim.1,n,hn,lim⟩,((reg.2.2 _ _).mp yy).2.2 _ vy⟩
  intro X hx Y hy
  obtain_dep ⟨_,m,hm,one⟩ := (cut X).mp hx
  obtain_dep ⟨_,n,hn,two⟩ := (cut Y).mp hy
  obtain_dep ⟨j,hj,mj,nj⟩ := join_nat Z hw hm hn
  obtain_dep ⟨L,lim⟩ := limit_at Z alg into w H U i j
  exact ⟨L,(cut _).mpr ⟨lim.1,j,hj,lim⟩,
    ((reg.2.2 _ _).mp (limit_grows one lim mj)).2.2,((reg.2.2 _ _).mp (limit_grows two lim nj)).2.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
