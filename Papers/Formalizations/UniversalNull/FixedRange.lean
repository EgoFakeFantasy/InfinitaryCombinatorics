import Formalizations.UniversalNull.CommonRandom
import Formalizations.UniversalNull.CompletePreimage
import Formalizations.UniversalNull.InputColumns

/-! Identify the image of the random extension of a fixed algebra by the two minimality properties. -/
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
open Samples.Pricing RandomInput
variable {Φ Ψ Λ Φ₁ Ψ₁ Λ₁ Δ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (pq : Projection_d pairs E J D V q) (paid : Fa_d pairs w D V b E J q)
    (one : RandomStage_d pairs w P D V b K B z A T t W C S y f H O G N k Ψ Φ)
    (two : RandomStage_d pairs w P E J c K₁ B₁ z A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁)
    (lo : ∀ i, M.mem i a ↔ M.mem i H ∧ i ≠ z)
    (hi : ∀ i, M.mem i a₁ ↔ M.mem i H₁ ∧ i ≠ z)

include one two in
theoremₛ fixed_range (small : PositivePart_d M U L o D V)
    (large : PositivePart_d M A₀ L o E J)
    (sec : Section_d pairs E J D V q r) (read : ∀ i x, ent i x r ↔ M.mem i D ∧ x = i)
    (left : IdleGenerated_d pairs D U Φ H O z Ψ H)
    (right : IdleGenerated_d pairs E U Φ₁ H₁ O₁ z Ψ₁ Q)
    (square : StableRandom_d pairs w D V b E J q C H O Φ Ψ X H₁ O₁ Φ₁ Ψ₁ z a a₁ F p I) :
    ∀ y, M.mem y Q ↔ ∃ x, ent x y F := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,src,_,_,cl,fl,_,_⟩ := one
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,dst,_,_,cl₁,fr,_,_⟩ := two
  obtain_dep ⟨_,_,_,_,_,_,hom,_,_,_,im,_,_,cols,cells⟩ := square
  have send i x y (id : M.mem i D) (ix : ent i x Φ) (iy : ent i y Φ₁) : ent x y F :=
    ((im _ _).mp (cols r sec i i x y ((read _ _).mpr ⟨id,rfl⟩) ix iy)).2
  obtainₛ W',ran := ⟪ranₛ(F)⟫ via hom.function.1,hom.function.2.1
  have range : ∀ y, M.mem y W' ↔ ∃ x, ent x y F := ran
  have sub : M.MemberSubset Q W' := by
    apply right.2.2.2 _ (complete_image Z src dst hom range)
    · intro i y ie iu iy
      have id := (small.1 _).mpr ⟨iu,((large.1 _).mp ie).2⟩
      obtain ⟨x,_,ix⟩ := fl.2.2 _ id
      exact (range _).mpr ⟨x,send i x y id ix iy⟩
    intro u y uy
    obtain ⟨x,_,ux⟩ := cl.1 u (cl₁.2 u y uy).1
    exact (range _).mpr ⟨x,cells _ _ _ ux uy⟩
  obtain_dep ⟨T',old,test⟩ := complete_preimage Z hom right.1
  have all : M.MemberSubset H T' := by
    apply left.2.2.2 T' old
    · intro i x id iu ix
      have ie := sec.1.output_mem_of_pairMember ((read i i).mpr ⟨id,rfl⟩)
      obtain ⟨y,_,iy⟩ := fr.2.2 i ie
      exact (test _ _ (send i x y id ix iy)).mpr ((right.2.1 _ ie _ iy).mp iu)
    intro u x ux
    obtain ⟨y,_,uy⟩ := cl₁.1 u (cl.2 u x ux).1
    exact (test _ _ (cells _ _ _ ux uy)).mpr (right.2.2.1 _ _ uy)
  intro y
  refine ⟨fun h => (range _).mp (sub _ h),?_⟩
  rintro ⟨x,xy⟩
  exact (test _ _ xy).mp (all _ (hom.function.input_mem_of_pairMember xy))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
