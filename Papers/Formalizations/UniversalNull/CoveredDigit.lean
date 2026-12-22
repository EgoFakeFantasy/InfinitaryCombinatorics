import Formalizations.UniversalNull.ZeroCover
import Formalizations.UniversalNull.ClopenTransport

/-! The converse smallness estimate and invariance of the testing denominator under checks. -/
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
open RandomInput Samples Samples.Mesh Samples.Disintegration Birth
variable (random : Full_d pairs w P D V)
    (reg : Forest.Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)
    (data : CellPrice_d pairs w P D B S z g)

include hw random reg data in
theoremₛ covered_digit (ha : M.mem a B) (ar : ent a r g)
    (m : Mesh Z hw) (err : Error_d pairs w P (m+1+1+1+1).val O)
    (cov : ∀ s, M.mem s a → Almost_d pairs w P s O)
    (mk : ent m.val k r) : ∀ i, ¬ M.mem i k := by
  by_cases zero : a = z
  · exact (data.1.2.1 _ _ ar).2.1 zero _ _ mk
  obtain_dep ⟨X,mx,xa⟩ := open_represents Z hw random ((reg.1 _).mp ha)
  have xd := positive_representative Z hw random reg zero mx.1 xa
  have le := cov _ ((xa _).mpr ⟨xd,almost_incl Z hw P (fun _ h => h)⟩)
  apply controlled_cell Z hw random reg data a X ha mx.1 xa m _ _ _ ar mk
  intro i hi
  obtain_dep ⟨U,eu,out⟩ := le i hi
  exact ⟨U,O,eu,err,fun x hx xu => Classical.byContradiction (fun xo => xu (out x hx xo))⟩

variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (nat : N₀.IsOmega (ι w))
local_alias "pairing" => kpair_interpretation_l N₀ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "mv" => move Z Z' ι inj all hw nat

include Z Z' inj all hw nat in
theoremₛ move_scale (ft : fin T) (ft' : Finite_d pairing (ι w) (ι T)) :
    (mv) (testScale Z hw ft) = testScale Z' nat ft' := by
  simp only [testScale,move_mul,move_add,move_one,move_size Z Z' ι inj all hw nat ft ft']

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
