import Formalizations.UniversalNull.CccGenerated
import Formalizations.UniversalNull.InputRigidity
import Formalizations.UniversalNull.StageRange

/-! Bound the full random completion by its generators. No cardinal bound on the pool of names is assumed. -/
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
open Forest Insertion Samples BooleanZF Compression Support
open Samples.Pricing RandomInput
variable {Φ Ψ Λ Φ₁ Ψ₁ Λ₁ Δ y₁ B₁ G₁ H₁ N₁ O₁ ι H' U' D' V' b' q' J' V₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (base : Cba_d pairs U L o) (old : Old_d pairs U L o Q)
    (src : OrderPair_d pairs L o Q U D V b E J c q)
    (one : RandomStage_d pairs w P D V b K B z A T t W C S y f H O G N k Ψ Φ)
    (two : RandomStage_d pairs w P E J c K₁ B₁ z A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁)
    (hom : Cbh_d pairs U L o H₁ O₁ z ι) (inj : ∀ i j y, ent i y ι → ent j y ι → i = j)
    (read : ∀ i y, ent i y Φ₁ ↔ M.mem i E ∧ ent i y ι)
    (lo : PositivePart_d M H O z a V₂)
    (hi : PositivePart_d M H₁ O₁ z a₁ J₂)
    (st : StableRandom_d pairs w D V b E J q C H O Φ Ψ X H₁ O₁ Φ₁ Ψ₁ z a a₁ F p I)
    (img : ∀ x, M.mem x Y ↔ ∃ i, ent i x F)

include hw py onto base two in
theoremₛ random_budget (part : PositiveCarrier_d pairs U L o E J c) (sa : Ground.Level_d pairs w a)
    (size : card U a) (price : Probability_d pairs w H₁ O₁ z σ) : card H₁ a := by
  have gen := stage_generated Z hw py base part.1 two enum onto
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,big,_,_,events,cols,_⟩ := two
  obtain_dep ⟨B,book⟩ := CantorMass.book Z w P
  obtainₛ h,fh,read := ⟪v ∈ B ↦ x ∈ H₁ | entry_sat_l(v,x,Ψ₁)⟫ using pairs
  case total =>
    intro v hv
    obtain_dep ⟨x,_,vx⟩ := events.1 _ ((book _).mp hv)
    exact ⟨x,vx⟩
  case unique => exact fun _ _ _ _ vx vy => (events.2 _ _ vx).2.2.1 _ vy
  case bound => exact fun _ _ _ vx => (events.2 _ _ vx).2.1
  obtainₛ F,rf := ⟪ranₛ(Φ₁)⟫ via cols.1,cols.2.1
  obtainₛ G,rg := ⟪ranₛ(h)⟫
  obtainₛ A,un := ⟪F ∪ G⟫
  have sub : M.MemberSubset A H₁ := by
    intro x hx
    rcases (un _).mp hx with h | h
    · exact ((rf _).mp h).elim fun _ e => cols.output_mem_of_pairMember e
    exact ((rg _).mp h).elim fun _ e => fh.output_mem_of_pairMember e
  have ia : M.IsInfiniteCardinal pairs w a :=
    ⟨sa.1.1,CantorMass.inc Z (sa.1.1.1.transitive.memberSubset sa.1.2.1)⟩
  have small := ZF.infinite_union_two_l pairs zf hw ia
    (CantorMass.trans Z (family_size Z cols rf) (CantorMass.trans Z
      (CantorMass.inc Z (fun _ h => ((part.1.1 _).mp h).1)) size))
    (CantorMass.trans Z (family_size Z fh rg) (CantorMass.trans Z (countable_book Z hw py book) ia.2)) un
  apply ccc_generated_size Z hw big (probability_ccc Z hw big price) sa sub small
  intro H old inc
  refine gen.2.2.2 H old (fun i _ _ _ ix => inc _ ((un _).mpr (.inl ((rf _).mpr ⟨i,ix⟩)))) ?_
  intro v x vx
  exact inc _ ((un _).mpr (.inr ((rg _).mpr ⟨v,(read _ _).mpr
    ⟨(book _).mpr (events.2 _ _ vx).1,vx⟩⟩)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
