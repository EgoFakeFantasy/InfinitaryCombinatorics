import Formalizations.UniversalNull.PairReduction
import Formalizations.UniversalNull.PrintExtensions

/-! Put a new ordinal above the old support and any specified bound. The subsequent fresh tags do not change the old initial segment. -/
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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)
open Forest RandomInput Insertion Samples
variable (ia : M.IsInfiniteCardinal pairs w a) (sc : M.IsCardinalSuccessor pairs c k)
    (sub : M.MemberSubset X c) (xs : card X a)

include hw ia sub xs in
theoremₛ adjoin_position (ac : M.mem α c) : ∃ Y, M.MemberSubset Y c ∧ card Y a ∧
    ∀ x, M.mem x Y ↔ M.mem x X ∨ x = α := by
  obtainₛ T,one := ⟪{α}⟫
  obtainₛ Y,both := ⟪X ∪ T⟫
  have small : card T w := by
    obtain_dep ⟨b,_,hb⟩ := hw.1.1
    obtainₛ j,fj,_read := ⟪x ∈ T ↦ y ∈ w | y = b⟫ using pairs
    exact ⟨j,fj,fun _ _ _ x y => ((one _).mp (fj.input_mem_of_pairMember x)).trans
      ((one _).mp (fj.input_mem_of_pairMember y)).symm⟩
  have law x := (both x).trans (or_congr Iff.rfl (one x))
  exact ⟨Y,fun _ h => ((law _).mp h).elim (sub _) (fun e => e.symm ▸ ac),
    ZF.infinite_union_two_l pairs zf hw ia xs (CantorMass.trans Z small ia.2) both,law⟩

include hw sk ia sc sub xs in
theoremₛ new_mark (ac : M.mem α c) :
    ∃ β Y, M.mem β c ∧ M.mem α β ∧ M.MemberSubset X β ∧ M.MemberSubset Y c ∧
      card Y a ∧ ∀ x, M.mem x Y ↔ M.mem x X ∨ x = β := by
  obtain_dep ⟨P,pc,small,raw⟩ := adjoin_position Z hw ia sub xs ac
  have ik : M.IsInfiniteCardinal pairs w k :=
    ⟨sk.1,CantorMass.trans Z ia.2 (inc Z (sk.1.1.transitive.memberSubset sk.2.1))⟩
  have ak := sc.1.1.transitive _ sc.2.1 _ sk.2.1
  obtain_dep ⟨β,bc,pb⟩ := strict_bound Z (ZFC.cardinal_succ_regular_l pairs Z hw ik sc) ak pc small
  obtain_dep ⟨Y,yc,ys,read⟩ := adjoin_position Z hw ia sub xs bc
  exact ⟨β,Y,bc,pb _ ((raw _).mpr (.inr rfl)),fun _ h => pb _ ((raw _).mpr (.inl h)),yc,ys,read⟩

variable (ob : M.IsOrdinal β) (xb : M.MemberSubset X β)
    (ins : ∀ x, M.mem x Y ↔ M.mem x X ∨ x = β)
    (high : HighExtension_d M Y N U G)

include Z ob xb ins high in
theoremₛ new_mark_cut : ∀ x, M.mem x X ↔ M.mem x U ∧ M.mem x β := by
  intro x
  refine ⟨fun h => ⟨high.1 _ ((ins _).mpr (.inl h)),xb _ h⟩,?_⟩
  rintro ⟨hu,hb⟩
  have hy : M.mem x Y := Classical.byContradiction fun out =>
    KP.mem_irrefl_d kp β (by
      have bx := high.2.1 _ hu out β ((ins _).mpr (.inr rfl))
      exact ob.transitive _ hb _ bx)
  exact ((ins _).mp hy).resolve_right fun eq => KP.mem_irrefl_d kp β (eq ▸ hb)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
