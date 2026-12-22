import Formalizations.UniversalNull.Reassociation
import Formalizations.UniversalNull.ShrinkSquare
import Formalizations.UniversalNull.GridRates

/-! Projection from the flat product and the inverse of the library rebracketing, as an adjoint pair. -/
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

variable (M : Structure.{u}) in
set_predicate OnFirst_d / onFirst_m (D p n) in M :=
  ⟪∀ x y, entry_sat_l(x,y,n) ↔ x ∈ D ∧ ∃ h a i,
    kpair_sat_l(x,h,a) ∧ entry_sat_l(h,i,p) ∧ kpair_sat_l(y,i,a)⟫

include pr snd iso path in
theoremₛ grid_rebracket : OnFirst_d M D p n := by
  intro x t
  refine (path _ _).trans ⟨?_,?_⟩
  · rintro ⟨y,xy,yt⟩
    obtain_dep ⟨h,a,b,s,xh,hb,sb,yh⟩ := iso.2.1 _ _ xy
    obtain_dep ⟨_,h',yh'⟩ := (snd _ _).mp yt
    have eq := (kpair_injective_l M yh yh').2
    exact ⟨iso.1.1.1.input_mem_of_pairMember xy,h,a,b,xh,hb,eq ▸ sb⟩
  rintro ⟨xd,h,a,b,xh,hb,tb⟩
  obtain_dep ⟨y,hy,xy⟩ := iso.1.1.1.2.2 _ xd
  obtain_dep ⟨k,u,i,s,xk,ki,si,yk⟩ := iso.2.1 _ _ xy
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xh xk
  obtain rfl := pr.1.1.2 _ _ _ hb ki
  obtain rfl := (pairs).unique tb si
  exact ⟨y,xy,(snd _ _).mpr ⟨hy,_,yk⟩⟩

include pd iso path in
theoremₛ grid_retract :
    ∃ j, Projection_d pairs E K D V j ∧ Section_d pairs E K D V j f ∧ Composite_d M j n d := by
  obtainₛ j,bj,rev := ⟪invₛ(f)⟫ via iso.1
  have le y z x a (yx : ent y x j) (za : ent z a j) : ent y z K ↔ ent x a V :=
    (iso.2.2 _ _ _ _ ((rev _ _).mp yx) ((rev _ _).mp za)).symm
  refine ⟨j,⟨bj.1.1,bj.2,fun _ _ _ _ yx za => (le _ _ _ _ yx za).mp,?_⟩,
    ⟨iso.1.1.1,fun _ _ xy => (rev _ _).mpr xy,fun _ _ _ _ yx az =>
      le _ _ _ _ yx ((rev _ _).mpr az)⟩,?_⟩
  · intro y x yx a ha ax
    obtain_dep ⟨z,hz,za⟩ := bj.2 _ ha
    exact ⟨z,hz,(le _ _ _ _ za yx).mpr ax,za⟩
  intro y t
  constructor
  · intro yt
    obtain_dep ⟨x,_,yx⟩ := bj.1.1.2.2 _ (pd.1.input_mem_of_pairMember yt)
    exact ⟨x,yx,(path _ _).mpr ⟨y,(rev _ _).mp yx,yt⟩⟩
  rintro ⟨x,yx,xt⟩
  obtain_dep ⟨u,xu,ut⟩ := (path _ _).mp xt
  exact iso.1.1.1.1.2 _ _ _ xu ((rev _ _).mp yx) ▸ ut

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
