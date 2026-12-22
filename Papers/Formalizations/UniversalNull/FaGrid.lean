import Formalizations.UniversalNull.GridFibreMap
import Formalizations.UniversalNull.ProjectedPrice

/-! Base change for the relative state condition. The common factor need not be a literal subset and its projection need not have a chosen section. -/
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

include hw od oc pr hb top in
theoremₛ fa_grid (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (fa : Fa_d pairs w D V b C S f)
    (ou : Cond_order_d M U T U) (right : Projection_d pairs U T D V g)
    (hu : M.mem c U) (high : ∀ u, M.mem u U → ent u c T)
    (grid : Grid_d M C S U T f g X R) (ph : Projection_d pairs X R U T h)
    (co : ∀ x u, ent x u h ↔ M.mem x X ∧ ∃ p, KPair_d M x p u) :
    Fa_d pairs w U T c X R h := by
  apply force_paid Z ou (Insertion.order Z grid oc ou) ph hu high enum onto
  intro Ξ gg e ce inj full Γ trace
  have ez := preserves_zfc_l ou Z gg
  obtain_dep ⟨p,gp⟩ := gg.inhabited
  have gc := gg.upward _ _ gp hu (high _ (gg.proper _ gp).1)
  obtain_dep ⟨X',R',Y',F',src,res,ox,dst,_,dense⟩ :=
    grid_fibre_map Z ez e inj full od oc ou pr right grid co gg trace
  obtain_dep ⟨S',rel,oy,price⟩ :=
    projected_price Z hw od oc pr hb top fa ou right gg gc e ce dst
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  exact ⟨X',R',src,fun _ _ hx hy => (res _ _).trans
    ⟨fun h => (edge _ _ _).mpr h.2.2,fun h => ⟨hx,hy,(edge _ _ _).mp h⟩⟩,
    ox,(price_by_dense ez ox oy (dense _ rel)).mpr price⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
