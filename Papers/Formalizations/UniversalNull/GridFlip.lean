import Formalizations.UniversalNull.FaGrid

/-! Exchange the coordinates of a relative product while retaining the actual projection graph. -/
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
variable (grid : Grid_d M C S U T f g X R) (rev : Grid_d M U T C S g f Y W)

variable (M : Structure.{u}) in
set_predicate ReversesPair_d / reversesPair_m (x y) in M :=
  ⟪∃ a b, kpair_sat_l(x,a,b) ∧ kpair_sat_l(y,b,a)⟫

include Z grid rev in
theoremₛ reversed_point (hx : M.mem x X) :
    ∃ y, M.mem y Y ∧ ReversesPair_d M x y := by
  obtain_dep ⟨p,hp,u,hu,key,i,pi,ui⟩ := (grid.1 _).mp hx
  obtain_dep ⟨y,pair⟩ := (pairs).total u p
  exact ⟨y,(rev.1 _).mpr ⟨u,hu,p,hp,pair,i,ui,pi⟩,p,u,key,pair⟩

include Z in
theoremₛ reverse_unique (hx : ReversesPair_d M x y) (hz : ReversesPair_d M x z) : y = z := by
  obtain_dep ⟨p,u,xp,yp⟩ := hx
  obtain_dep ⟨q,v,xq,zq⟩ := hz
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xp xq
  exact kpair_unique_l M Z.1 yp zq

include grid rev in
theoremₛ flip_grid :
    ∃ H, Projection_d pairs X R Y W H ∧
      ∀ x y, ent x y H ↔ M.mem x X ∧ ReversesPair_d M x y := by
  obtainₛ H,fh,law := ⟪x ∈ X ↦ y ∈ Y | reversesPair_sat_l(x,y)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨y,_,xy⟩ := reversed_point Z grid rev hx
    exact ⟨y,xy⟩
  case unique => exact fun _ _ _ _ => reverse_unique Z
  case bound =>
    intro x y hx xy
    obtain_dep ⟨z,hz,xz⟩ := reversed_point Z grid rev hx
    exact reverse_unique Z xz xy ▸ hz
  have onto y (hy : M.mem y Y) : ∃ x, M.mem x X ∧ ent x y H := by
    obtain_dep ⟨x,hx,u,p,yu,xp⟩ := reversed_point Z rev grid hy
    exact ⟨x,hx,(law _ _).mpr ⟨hx,p,u,xp,yu⟩⟩
  have move x y a b (xa : ent x a H) (yb : ent y b H) : ent x y R ↔ ent a b W := by
    obtain_dep ⟨hx,p,u,xp,au⟩ := (law _ _).mp xa
    obtain_dep ⟨hy,q,v,yq,bv⟩ := (law _ _).mp yb
    have ha := fh.output_mem_of_pairMember xa
    have hb := fh.output_mem_of_pairMember yb
    rw [grid.2 x y,rev.2 a b,and_iff_right hx,and_iff_right hy,coord xp yq,
      and_iff_right ha,and_iff_right hb,coord au bv,and_comm]
  refine ⟨H,⟨fh,onto,fun _ _ _ _ xa yb => (move _ _ _ _ xa yb).mp,?_⟩,law⟩
  intro x a xa b hb ba
  obtain_dep ⟨y,hy,yb⟩ := onto _ hb
  exact ⟨y,hy,(move _ _ _ _ yb xa).mpr ba,yb⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
