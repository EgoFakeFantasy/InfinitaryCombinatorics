import Formalizations.UniversalNull.NewMark

/-! Old positions are unchanged and the new mark gets exactly the old order type. -/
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
variable (ob : M.IsOrdinal β) (xb : M.MemberSubset X β)
    (ins : ∀ x, M.mem x Y ↔ M.mem x X ∨ x = β)
    (high : HighExtension_d M Y N U G)
    (old : Or_subset_rank_d pairs X θ r) (rank : Or_subset_rank_d pairs U η s)

include ob xb ins high old rank in
theoremₛ appended_rank :
    ent β θ s ∧ M.mem θ η ∧ (∀ α n, ent α n r → ent α n s) ∧
      ∀ α n, ent α n s → M.mem n θ → ent α n r := by
  have cut := new_mark_cut Z ob xb ins high
  obtain_dep ⟨m,mη,bm⟩ := rank.2.1.1.1.2.2 β (high.1 _ ((ins _).mpr (.inr rfl)))
  have same α n (an : ent α n r) : ent α n s := by
    obtain_dep ⟨l,_,al⟩ := rank.2.1.1.1.2.2 _ ((cut _).mp
      (old.2.1.1.1.input_mem_of_pairMember an)).1
    exact or_subset_rank_restrict_l pairs zf ob cut rank old al an ▸ al
  have back α n (an : ent α n s) (nm : M.mem n m) : ent α n r := by
    have ax := (cut _).mpr ⟨rank.2.1.1.1.input_mem_of_pairMember an,(rank_order Z rank an bm).mp nm⟩
    obtain_dep ⟨i,_,ai⟩ := old.2.1.1.1.2.2 _ ax
    exact rank.2.1.1.1.1.2 _ _ _ (same _ _ ai) an ▸ ai
  have eq : θ = m := by
    apply Z.1.eq_of_same_members
    intro n
    constructor
    · intro hn
      obtain_dep ⟨α,hα,an⟩ := old.2.1.2 _ hn
      exact (rank_order Z rank (same _ _ an) bm).mpr (xb _ hα)
    intro nm
    obtain_dep ⟨α,_,an⟩ := rank.2.1.2 _ (rank.1.transitive _ mη _ nm)
    exact old.2.1.1.1.output_mem_of_pairMember (back _ _ an nm)
  subst m
  exact ⟨bm,mη,same,back⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
