import Formalizations.UniversalNull.RangeFace
import Formalizations.UniversalNull.StageColumnsSection
import Formalizations.UniversalNull.InputRange

/-! Positive elements of a lifted cut are exactly the image of the stable random section. -/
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

include src one two lo hi st img in
theoremₛ stage_range (dst : OrderPair_d pairs O₁ z Y H₁ D' V' b' a₁ J₂ u q') :
    Old_d pairs H₁ O₁ z Y ∧
    (∀ v, M.mem v D' ↔ ∃ i, ent i v I) ∧
    (∀ i x v, ent i x Φ → ent i v Φ₁ → ent x v I) ∧
    (∀ i, M.mem i D → M.mem i E) := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,small,_,_,_,fl,_⟩ := one
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,big,_⟩ := two
  obtain_dep ⟨_,_,_,_,_,_,h,_,_,s,r,_,_,send,_⟩ := st
  obtain_dep ⟨J₀,sec,id⟩ := src.2.2.2
  have inc i (hi : M.mem i D) : M.mem i E := sec.1.output_mem_of_pairMember
    ((id _ _).mpr ⟨hi,rfl⟩)
  refine ⟨complete_image Z small big h img,?_,?_,inc⟩
  · intro v
    rw [dst.1.1.1 v]
    constructor
    · rintro ⟨vY,n⟩
      obtain_dep ⟨i,iv⟩ := (img _).mp vY
      have nz : i ≠ z := by
        intro eq
        subst i
        exact n (h.function.1.2 _ _ _ iv h.zero)
      exact ⟨i,(r _ _).mpr ⟨(lo.1 _).mpr ⟨h.function.input_mem_of_pairMember iv,nz⟩,iv⟩⟩
    rintro ⟨i,iv⟩
    exact ⟨(img _).mpr ⟨i,((r _ _).mp iv).2⟩,((hi.1 _).mp
      (s.1.output_mem_of_pairMember iv)).2⟩
  intro i x v ix iv
  exact send _ sec _ _ _ _ ((id _ _).mpr ⟨(fl.input_mem_of_pairMember ix),rfl⟩) ix iv

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
