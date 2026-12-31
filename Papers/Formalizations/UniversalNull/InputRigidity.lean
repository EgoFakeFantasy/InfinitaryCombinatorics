import Formalizations.UniversalNull.CompleteEqualizer
import Formalizations.UniversalNull.InputColumns
import Formalizations.UniversalNull.TrivialInput

/-! A complete map out of a full random extension is determined by the old columns and the clopen tests. -/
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
open RandomInput Prefix Support

open BooleanZF
variable {Φ Ψ : M.Domain}
    (base : Cba_d pairs K L o) (part : PositivePart_d M K L o B R)
    (stage : RandomStage_d pairs w P B R b X Y z A T t W C S c f D V g J k Ψ Φ)

include hw py base part stage in
theoremₛ stage_generated (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    IdleGenerated_d pairs B K Φ D V z Ψ D := by
  obtain_dep ⟨j,col,_,gen⟩ := trivial_input Z hw py enum onto base part stage
  exact input_columns Z base part stage col gen

theoremₛ rigid_input (gen : IdleGenerated_d pairs B K Φ D V z Ψ D)
    (alg : Cba_d pairs H O a) (left : Cbh_d pairs D V z H O a F)
    (right : Cbh_d pairs D V z H O a G)
    (cols : ∀ i x, ent i x Φ → ∀ y, ent x y F → ent x y G)
    (events : ∀ u x, ent u x Ψ → ∀ y, ent x y F → ent x y G) : F = G := by
  obtain_dep ⟨Q,old,read⟩ := complete_equalizer Z alg left right
  have all : M.MemberSubset D Q := gen.2.2.2 Q old
    (fun i x ib ik ix => (read _).mpr ⟨(gen.2.1 i ib x ix).mp ik,cols i x ix⟩)
    (fun u x ux => (read _).mpr ⟨gen.2.2.1 u x ux,events u x ux⟩)
  have send x (hx : M.mem x D) := ((read _).mp (all x hx)).2
  apply left.function.1.1.eq_of_pairMember_iff Z.1 right.function.1.1
  intro x y
  refine ⟨fun xy => send x (left.function.input_mem_of_pairMember xy) y xy,?_⟩
  intro xy
  have hx := right.function.input_mem_of_pairMember xy
  obtain_dep ⟨t,_,xt⟩ := left.function.2.2 _ hx
  exact right.function.1.2 _ _ _ (send _ hx _ xt) xy ▸ xt

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
