import Formalizations.UniversalNull.GridFlip
import Formalizations.UniversalNull.FaRestriction

/-! Transfer a relative state statement for the second projection to the opposite presentation. -/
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

theoremₛ flipped_composite (flip : Projection_d pairs Y W X R H)
    (law : ∀ y x, ent y x H ↔ M.mem y Y ∧ ReversesPair_d M y x)
    (fst : ∀ x p, ent x p a ↔ M.mem x X ∧ ∃ u, KPair_d M x p u)
    (snd : ∀ y p, ent y p b ↔ M.mem y Y ∧ ∃ u, KPair_d M y u p) :
    Composite_d M H a b := by
  intro y p
  constructor
  · intro yp
    obtain_dep ⟨hy,u,yp'⟩ := (snd _ _).mp yp
    obtain_dep ⟨x,hx,yx⟩ := flip.1.2.2 _ hy
    obtain_dep ⟨_,v,q,yv,xq⟩ := (law _ _).mp yx
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M yp' yv
    exact ⟨x,yx,(fst _ _).mpr ⟨hx,_,xq⟩⟩
  rintro ⟨x,yx,xp⟩
  obtain_dep ⟨hy,v,q,yv,xq⟩ := (law _ _).mp yx
  obtain_dep ⟨_,u,xp'⟩ := (fst _ _).mp xp
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xp' xq
  exact (snd _ _).mpr ⟨hy,_,yv⟩

include grid in
theoremₛ fa_first (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (oc : Cond_order_d M C S C) (ou : Cond_order_d M U T U)
    (pr : Projection_d pairs C S D V f) (right : Projection_d pairs U T D V g)
    (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)
    (pa : Projection_d pairs X R C S a)
    (fst : ∀ x p, ent x p a ↔ M.mem x X ∧ ∃ u, KPair_d M x p u)
    (other : ∀ Y W b, Grid_d M U T C S g f Y W → Projection_d pairs Y W C S b →
      (∀ y p, ent y p b ↔ M.mem y Y ∧ ∃ u, KPair_d M y u p) → Fa_d pairs w C S c Y W b) :
    Fa_d pairs w C S c X R a := by
  obtain_dep ⟨Y,W,swap⟩ := make_grid Z U T C S g f
  obtain_dep ⟨H,flip,law⟩ := flip_grid Z swap grid
  obtain_dep ⟨b,pb,snd⟩ := Insertion.second Z right pr swap
  exact fa_shrink Z oc (Insertion.order Z grid oc ou) pa hc high enum onto
    (Insertion.order Z swap ou oc) flip pb (flipped_composite Z flip law fst snd)
    (other _ _ _ swap pb snd)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
