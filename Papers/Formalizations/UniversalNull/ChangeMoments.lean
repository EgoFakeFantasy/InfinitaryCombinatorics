import Formalizations.UniversalNull.OldMasks
import Formalizations.UniversalNull.ChangedInput

/-! Compare arbitrary changes of input using only the two ground section integrals on old boxes. Their names and the partial Boolean algebras may be different. -/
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
open Forest Insertion RandomInput Compression BooleanZF Birth Samples Samples.Disintegration
variable (rand : Full_d pairs w P D R) (reg : Forest.Regular_d M D R B S z)
    (alg : Cba_d pairs B S z)
local_alias "bor" => Borel_d pairs w P
local_alias "rep" => RandomInput.Represents_d pairs w P D
local_alias "cl" => Clopen_d M w P
variable (old : Old_d pairs B S z H)
    (containsClopens : ∀ X, cl X → ∀ x, M.mem x B → rep X x → M.mem x H)
open YesMetaZFC.SetTheory.InnerModel
variable {Λ Δ χ : M.Domain}
    (book : ClosedBook_d M w P Λ) (code : MaskBook_d pairs w P D B Δ)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
variable {Ω χ₀ χ₁ ρ₀ ρ₁ N₀ N₁ M₀ M₁ F₀ F₁ σ₀ σ₁ : M.Domain}
    (covers : CoversClopens_d M w I Λ Δ)
    (charge : CellPrice_d pairs w P D B S z σ)
    (read₀ : InterpretsMasks_d pairs w P D I Λ Δ ρ₀)
    (read₁ : InterpretsMasks_d pairs w P D I Λ Δ ρ₁)
    (input₀ : ChangedInput_d pairs w X₀ Y₀ z σ₀ T₀ D R P B S A E F₀ q₀ ρ₀ σ f u₀ χ₀ t₀)
    (input₁ : ChangedInput_d pairs w X₁ Y₁ z σ₁ T₁ D R P B S C L F₁ q₁ ρ₁ σ g u₁ χ₁ t₁)

variable (Ω₀ : kpair_convention_l.Interpretation M) in
set_predicate BoxCost_d / boxCost_m (A E q χ f x a r) in M using Ω₀ :=
  ⟪∃ v j d, entry_sat_l(x,v,χ) ∧ entry_sat_l(a,j,q) ∧ BooleanZF.meet_sat_d(A,E,v,j,d) ∧
    entry_sat_l(d,r,f)⟫

include input₀ in
theoremₛ changed_moment (aw : ent a W ρ₀) (xr : BoxCost_d pairs A E q₀ χ₀ f x a r) :
    MaskedMoment_d pairs w D R P B S z σ t₀ x W r := by
  obtain_dep ⟨v,j,d,xv,aj,m,dr⟩ := xr
  obtain_dep ⟨G,ng,change⟩ := input₀.2.2.2.2.1
  obtain_dep ⟨i,k,l,ci,ck,cl',law⟩ := change _ _ _ _ _ _ xv aj aw m
  have mask : NameMask_d M D R P t₀ u₀ W x d := ⟨G,i,k,l,ng,ci,ck,cl',law⟩
  exact moment_of_integral Z input₀.1.2.2.1 mask input₀.1.1 input₀.1.2.2.2.1 dr

include hw rand reg alg onto covers charge read₀ read₁ input₀ input₁ in
theoremₛ compare_changes (hx : M.mem x A) (hy : M.mem y C)
    (agree : ∀ a, M.mem a I → ∃ r s, BoxCost_d pairs A E q₀ χ₀ f x a r ∧
      BoxCost_d pairs C L q₁ χ₁ g y a s ∧ ValueEq_d M r s) :
    CrossPrice_d M D R P t₀ t₁ x y := by
  obtain_dep ⟨Q,tests,read⟩ := clopen_tests Z hw rand reg alg
  apply masked_uniqueness Z hw alg hx rand.2.2.1 reg enum onto rand.2.1.2.1 rand.2.2.2.2
    input₀.2.1 input₁.2.1 hy charge.1 charge.2.1 tests
  intro W wq
  obtain ⟨_,X,cx,xw⟩ := (read _).mp wq
  obtain_dep ⟨a,ai,Y,ay,cy⟩ := covers P rand.2.1.1 X cx
  obtain_dep ⟨r,s,xr,ys,eq⟩ := agree _ ai
  exact ⟨r,s,changed_moment Z input₀ ((read₀ _ ai _).mpr ⟨Y,X,ay,cy,xw⟩) xr,
    changed_moment Z input₁ ((read₁ _ ai _).mpr ⟨Y,X,ay,cy,xw⟩) ys,eq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
