import Formalizations.UniversalNull.SmallSubsets
import Formalizations.UniversalNull.FiniteAntichain
import Formalizations.UniversalNull.DenseProbability
import Formalizations.UniversalNull.OccurrenceName

/-! Under CH, a countable antichain from a small dense set suffices to name each Boolean value, including zero. -/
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
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}
variable {Δ Γ Λ Φ Ψ Ξ Θ z₀ z₁ : M.Domain}
open RandomInput

variable (alg : BooleanZF.Cba_d pairs B S z) (eb : M.MemberSubset E B)
    (dense : ∀ x, M.mem x B → x ≠ z → ∃ y, M.mem y E ∧ y ≠ z ∧ ent y x S)
    (cc : Ccc_d M pairs w B S z)

include hw alg in
theoremₛ probability_ccc (pf : Probability_d pairs w B S z f) : Ccc_d M pairs w B S z := by
  have finite := (boolean_iff Z).mpr alg.toBoolean_d
  obtain_dep ⟨J,I,H,F,_,pan,tr,_,pos,_⟩ := representation_in_model Z _ _ _ _ _ hw finite pf
  intro X anti
  apply chain_in_model Z w B S z J I H F hw finite.1 pan tr pos X
  refine ⟨fun _ hx => (anti.1 _ hx).1,fun h => (anti.1 _ h).2 rfl,?_⟩
  intro x hx y hy m meet nz
  obtain ⟨mx,my⟩ := BooleanZF.meet_bounds_d pairs alg.order meet
  exact anti.2 _ _ hx hy ⟨m,⟨meet.1,nz,mx⟩,my⟩

include alg eb dense cc in
theoremₛ countable_sup (hx : M.mem x B) :
    ∃ I, M.MemberSubset I E ∧ card I w ∧ BooleanZF.Bsup_d pairs B S I x := by
  have below : Dense_d M B S z (fun q => M.mem q E) x := by
    intro q qx
    obtain_dep ⟨p,hp,nz,pq⟩ := dense _ qx.1 qx.2.1
    exact ⟨p,⟨eb _ hp,nz,pq⟩,hp⟩
  obtain_dep ⟨I,anti,sub,pred⟩ := antichain_dense_l Z (Forest.boolean_order Z alg) hx below
  exact ⟨I,fun _ h => (sub _ h).1,cc _ anti,hx,fun _ h => (sub _ h).2.2.2,
    fun y hy up => cover_le Z alg hx hy up pred (fun _ h => (anti.1 _ h).1)⟩

include hw alg eb dense cc in
theoremₛ small_completion (sa : Ground.Level_d pairs w a) (se : card E a) : card B a := by
  have ia : M.IsInfiniteCardinal pairs w a :=
    ⟨sa.1.1,CantorMass.inc Z (sa.1.1.1.transitive.memberSubset sa.1.2.1)⟩
  obtainₛ Q,cut := ⟪I ∈ 𝒫(E) | Formula.satisfies_cardinalLessOrEqual_iff(I,w)⟫ using pairs
  have bound : card Q a := small_subsets Z hw ia sa (CantorMass.refl Z w) se
    (fun I h => (cut I).mp h)
  obtainₛ F,ff,read := ⟪I ∈ Q ↦ x ∈ B | BooleanZF.bsup_sat_l(B,S,I,x)⟫ using pairs
  case total =>
    intro I hi
    exact alg.sup I (fun p hp => eb _ (((cut _).mp hi).1 _ hp))
  case unique =>
    intro I hi x y sx sy
    exact alg.order.antisymm _ _ sx.1 sy.1 (sx.2.2 _ sy.1 sy.2.1) (sy.2.2 _ sx.1 sx.2.1)
  case bound => exact fun _ _ _ h => h.1
  refine CantorMass.trans Z (ZFC.surjection_bound_l pairs Z ff ?_) bound
  intro x hx
  obtain_dep ⟨I,sub,small,sup⟩ := countable_sup Z alg eb dense cc hx
  have hi := (cut _).mpr ⟨sub,small⟩
  exact ⟨I,hi,(read _ _).mpr ⟨hi,sup⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
