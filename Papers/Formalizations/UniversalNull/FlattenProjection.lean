import Formalizations.UniversalNull.Insertion
import Formalizations.UniversalNull.FaFirst

/-! The inverse of the existing rebracketing is a projection and preserves the last coordinate. -/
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

theoremₛ flatten_projection (iso : Iso_d pairs p D V E K f)
    (snd : ∀ x a, ent x a l ↔ M.mem x D ∧ ∃ u, KPair_d M x u a)
    (inr : ∀ y t, ent y t g ↔ M.mem y E ∧ ∃ u, KPair_d M y u t)
    (inner : ∀ t a, ent t a h ↔ M.mem t L ∧ ∃ b, KPair_d M t b a)
    (pg : Projection_d pairs E K L W g)
    (comp : Composite_d M g h m) :
    ∃ j, Projection_d pairs E K D V j ∧ Composite_d M j l m := by
  obtainₛ j,bj,rev := ⟪invₛ(f)⟫ via iso.1
  have ord y z x a (yx : ent y x j) (za : ent z a j) : ent y z K ↔ ent x a V :=
    (iso.2.2 _ _ _ _ ((rev _ _).mp yx) ((rev _ _).mp za)).symm
  refine ⟨j,⟨bj.1.1,bj.2,fun _ _ _ _ yx za => (ord _ _ _ _ yx za).mp,?_⟩,?_⟩
  · intro y x yx a ha ax
    obtain_dep ⟨z,hz,za⟩ := bj.2 _ ha
    exact ⟨z,hz,(ord _ _ _ _ za yx).mpr ax,za⟩
  intro y a
  refine (comp _ _).trans ⟨?_,?_⟩
  · rintro ⟨t,yt,ta⟩
    obtain_dep ⟨x,hx,yx⟩ := bj.1.1.2.2 _ (pg.1.input_mem_of_pairMember yt)
    obtain_dep ⟨u,v,b,s,xv,_,sv,ys⟩ := iso.2.1 _ _ ((rev _ _).mp yx)
    obtain_dep ⟨_,_,yt'⟩ := (inr _ _).mp yt
    obtain rfl := (kpair_injective_l M ys yt').2
    obtain_dep ⟨_,_,ta'⟩ := (inner _ _).mp ta
    obtain rfl := (kpair_injective_l M sv ta').2
    exact ⟨x,yx,(snd _ _).mpr ⟨hx,_,xv⟩⟩
  rintro ⟨x,yx,xa⟩
  obtain_dep ⟨u,v,b,s,xv,_,sv,ys⟩ := iso.2.1 _ _ ((rev _ _).mp yx)
  obtain_dep ⟨_,_,xa'⟩ := (snd _ _).mp xa
  obtain rfl := (kpair_injective_l M xv xa').2
  have ys' := (inr _ _).mpr ⟨bj.1.1.input_mem_of_pairMember yx,u,ys⟩
  exact ⟨s,ys',(inner _ _).mpr ⟨pg.1.output_mem_of_pairMember ys',b,sv⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
