import Formalizations.UniversalNull.PriceColumns
import Formalizations.UniversalNull.KernelEmbedding

/-! The pricing map sends every regular open, including the empty open, to the Boolean element it represents. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing

open Samples Samples.Average Samples.Disintegration Birth BooleanZF
open YesMetaZFC.SetTheory.InnerModel
open Prefix
variable (src : Cba_d pairs Y L o) (pos : PositivePart_d M Y L o B R)
    (reg : Forest.Regular_d M B R K H z)
    (cols : PriceColumns_d pairs Y L o B R K H z D V F Φ δ j)
    {Γ : M.Domain → Prop} (gen : Generic_d M B R B Γ)

include src pos reg cols in
theoremₛ price_principal (xp : ent X p δ) : PrincipalPart_d M B L p X := by
  have ox := (reg.1 _).mp (cols.1.function.input_mem_of_pairMember xp)
  obtain_dep ⟨q,hq,cut⟩ := represented_part Z src pos ox
  by_cases eq : q = o
  · have empty : X = z := by
      apply Z.1.eq_of_same_members
      intro i
      refine iff_of_false (fun ix => ?_) (reg.2.1 i)
      obtain ⟨ib,iq⟩ := (cut i).mp ix
      obtain ⟨hi,ne⟩ := (pos.1 _).mp ib
      exact ne (src.order.antisymm _ _ hi src.bot_mem (eq ▸ iq) (src.bot_le _ hi))
    have ep : p = q := (cols.1.function.1.2 _ _ _ xp (empty.symm ▸ cols.1.zero)).trans eq.symm
    exact ep.symm ▸ cut
  have qb := (pos.1 _).mpr ⟨hq,eq⟩
  have pr : Rpr_d B R B q X := by
    refine ⟨ox,(cut _).mpr ⟨qb,src.order.refl _ hq⟩,?_⟩
    intro W ow qw i ix
    obtain ⟨ib,iq⟩ := (cut i).mp ix
    exact ow.2.1 _ _ qb ⟨ib,Insertion.proper Z ib,(pos.2 _ _).mpr ⟨ib,qb,iq⟩⟩ qw
  obtain_dep ⟨U,op,uq⟩ := cols.2.2.2.2.1 _ qb
  have ep := cols.1.function.1.2 _ _ _ xp (op.unique_l zf pr ▸ uq)
  exact ep.symm ▸ cut

include src pos reg cols gen in
theoremₛ price_trace (xp : ent X p δ) : (∃ q, Γ q ∧ M.mem q X) ↔ Γ p := by
  have cut := price_principal Z src pos reg cols xp
  have hp := cols.1.function.output_mem_of_pairMember xp
  constructor
  · rintro ⟨q,gq,qx⟩
    exact lift_hit Z src pos gen gq hp ((cut _).mp qx).2
  exact fun gp => ⟨p,gp,(cut _).mpr ⟨(gen.proper _ gp).1,src.order.refl _ hp⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
