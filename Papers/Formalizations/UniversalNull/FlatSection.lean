import Formalizations.UniversalNull.FlatColumns

/-! An adjoint pair lifts coordinatewise, and the lifted maps commute strictly along old paths. -/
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
variable (oh : Cond_order_d M H R H) (ob : Cond_order_d M B J B) (oa : Cond_order_d M A S A)
    (pr : Projection_d pairs H R B J p) (base : Projection_d pairs B J U T g)
    (other : Projection_d pairs A S U T q)
    (comp : Composite_d M p g r) (mid : Grid_d M B J A S g q L W)
    (flat : Grid_d M H R A S r q D V)
    (pl : Projection_d pairs L W B J l)
    (fst : ∀ t b, ent t b l ↔ M.mem t L ∧ ∃ a, KPair_d M t b a)
    (nested : Grid_d M H R L W p l E K)
    (pd : Projection_d pairs E K L W d)
    (snd : ∀ y t, ent y t d ↔ M.mem y E ∧ ∃ h, KPair_d M y h t)
    (iso : Iso_d pairs p D V E K f)
    (pn : Projection_d pairs D V L W n)
    (path : Composite_d M f d n)

include comp mid flat pn in
theoremₛ flat_section (sec : Section_d pairs H R B J p P) (drop : OnFirst_d M D p n) :
    ∃ F, Section_d pairs D V L W n F ∧ OnFirst_d M L P F := by
  obtainₛ F,ff,read := ⟪x ∈ L ↦ y ∈ D | ∃ i a h, kpair_sat_l(x,i,a) ∧
    entry_sat_l(i,h,P) ∧ kpair_sat_l(y,h,a)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨i,hi,a,_,xi,_⟩ := (mid.1 _).mp hx
    obtain_dep ⟨h,_,ih⟩ := sec.1.2.2 _ hi
    obtain_dep ⟨y,yh⟩ := (pairs).total h a
    exact ⟨y,i,a,h,xi,ih,yh⟩
  case unique =>
    rintro x _ y z ⟨i,a,h,xi,ih,yh⟩ ⟨j,b,k,xj,jk,zk⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M xi xj
    obtain rfl := sec.1.1.2 _ _ _ ih jk
    exact (pairs).unique yh zk
  case bound =>
    rintro x y hx ⟨i,a,h,xi,ih,yh⟩
    obtain_dep ⟨j,_,b,hb,xj,u,ju,bu⟩ := (mid.1 _).mp hx
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M xi xj
    exact (flat.1 _).mpr ⟨_,sec.1.output_mem_of_pairMember ih,_,hb,yh,u,
      (comp _ _).mpr ⟨_,sec.2.1 _ _ ih,ju⟩,bu⟩
  refine ⟨F,⟨ff,?_,?_⟩,read⟩
  · intro t y ty
    obtain_dep ⟨_,i,a,h,ti,ih,yh⟩ := (read _ _).mp ty
    exact (drop _ _).mpr ⟨ff.output_mem_of_pairMember ty,_,_,_,yh,sec.2.1 _ _ ih,ti⟩
  intro x t u y xt uy
  obtain_dep ⟨xd,h,a,i,xh,hi,ti⟩ := (drop _ _).mp xt
  obtain_dep ⟨ul,j,b,k,uj,jk,yk⟩ := (read _ _).mp uy
  have yd := ff.output_mem_of_pairMember uy
  have tl := pn.1.output_mem_of_pairMember xt
  refine (flat.2 _ _).trans ((and_iff_right xd).trans ((and_iff_right yd).trans ?_))
  exact (coord xh yk).trans ((and_congr (sec.2.2 _ _ _ _ hi jk) Iff.rfl).trans
    ((coord ti uj).symm.trans (((mid.2 t u).trans ((and_iff_right tl).trans
      (and_iff_right ul))).symm)))

theoremₛ on_first_composition (ff : fn F D L) (fg : fn G L E) (ft : fn I D E)
    (first : OnFirst_d M D p F) (next : OnFirst_d M L q G)
    (last : OnFirst_d M D r I) (eq : Composite_d M p q r) : Composite_d M F G I := by
  apply compose_on_points Z ff fg ft
  intro x y z xy yz
  obtain_dep ⟨xd,h,a,i,xh,hi,yi⟩ := (first _ _).mp xy
  obtain_dep ⟨_,j,b,k,yj,jk,zk⟩ := (next _ _).mp yz
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M yi yj
  exact (last _ _).mpr ⟨xd,_,_,_,xh,(eq _ _).mpr ⟨_,hi,jk⟩,zk⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
