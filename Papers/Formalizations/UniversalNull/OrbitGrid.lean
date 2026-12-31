import Formalizations.UniversalNull.OrbitPrice
import Formalizations.UniversalNull.GridFibreMap

/-! Adjoin an extra copy of the first cut over its fixed algebra. Any endpoint projecting to that cut already supplies the generic required by the orbit argument. -/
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
open Support
variable (alg : BooleanZF.Cba_d pairs B W z) (act : Action_d pairs B W G A)
    (part : PositivePart_d M B W z C S) (fixedPart : PositivePart_d M A W z D V)
    (pr : Projection_d pairs C S D V f)
    (read : ∀ p i, ent p i f ↔ M.mem p C ∧ Ceiling_d M W A p i)
    {Ξ : M.Domain → Prop} (gg : Generic_d M C S C Ξ)
local_alias "baseGen" => projected M D V f Ξ
local_alias "alive" => Accepted M f baseGen
variable (fnG : fn N w G) (ontoG : ∀ g, M.mem g G → ∃ n, M.mem n w ∧ ent n g N)
variable (ou : Cond_order_d M U T U) (right : Projection_d pairs U T D V g)
    (hc : M.mem c U) (high : ∀ u, M.mem u U → ent u c T)
    (pg : Projection_d pairs U T C S l) (comp : Composite_d M l f g)
    (grid : Grid_d M C S U T f g X R) (ph : Projection_d pairs X R U T h)
    (co : ∀ x u, ent x u h ↔ M.mem x X ∧ ∃ p, KPair_d M x p u)

include hw alg act part fixedPart pr read fnG ontoG ou right hc high pg comp grid ph co in
theoremₛ orbit_grid (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    Fa_d pairs w U T c X R h := by
  have oc := part_order Z alg (fun _ h => h) part
  have od := part_order Z alg (fun x hx => ((act.2.2.2.2 _).mp hx).1) fixedPart
  apply force_paid Z ou (Insertion.order Z grid oc ou) ph hc high enum onto
  intro Ω gs e _ inj full Γ trace
  have ez := preserves_zfc_l ou Z gs
  obtain_dep ⟨X',R',Y',F',src,res,ox,dst,_,dense⟩ :=
    grid_fibre_map Z ez e inj full od oc ou pr right grid co gs trace
  obtain_dep ⟨Δ,trans⟩ := projected_trace Z ez e inj full trace C S l
  have gc := project_generic Z oc pg gs
  have eq := through_two Z (G := Ω) od oc pg pr comp
  rw [← eq] at dst
  obtain_dep ⟨S',rel,oy,price⟩ :=
    orbit_price Z hw alg act part fixedPart pr read gc fnG ontoG ez e inj full trans dst
  exact ⟨X',R',src,mask_order Z ez e inj full res,ox,
    (price_by_dense ez ox oy (dense _ rel)).mpr price⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
