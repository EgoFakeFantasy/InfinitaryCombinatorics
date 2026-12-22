import Formalizations.UniversalNull.LiftedTiles
import Formalizations.UniversalNull.StableRandomRule

/-! Recover the adjoint projection of the actual random-stage columns on the restricted positive part. -/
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

include one in
theoremₛ stage_columns_section {V₀ : M.Domain} (source : BooleanStage_d pairs D V)
    (pos : PositivePart_d M H O z a V₀) :
    ∃ π, ProjectSection_d pairs a V₀ D V π Φ := by
  obtain_dep ⟨L,sec,_,law⟩ := stage_section Z one
  obtain_dep ⟨_,_,_,_,_,_,_,_,oc,_,_,_,_,pr,_,reg,alg,_,_,_,ff,_,_⟩ := one
  obtain_dep ⟨h,fh,read⟩ := principal_table Z oc reg
  have small p x (px : ent p x h) : M.mem x a :=
    (pos.1 _).mpr ⟨fh.output_mem_of_pairMember px,fun eq => reg.2.1 _ (eq ▸ (read _ _ px).2.1)⟩
  have fg : fn h C a := by
    refine ⟨fh.1,fh.2.1,?_⟩
    intro p hp
    obtain_dep ⟨x,_,px⟩ := fh.2.2 _ hp
    exact ⟨x,small _ _ px,px⟩
  have stage : OpenPart_d pairs C S H O z a V₀ h := ⟨reg,alg,pos,fg,read⟩
  have send i p x (ip : ent i p L) (px : ent p x h) : ent i x Φ := by
    obtain_dep ⟨y,_,iy⟩ := ff.2.2 _ (sec.1.input_mem_of_pairMember ip)
    exact (law _ _ _ ip iy).unique_l zf (read _ _ px) ▸ iy
  have comp := compose_on_points Z sec.1 fh ff send
  have valid : fn Φ D a := by
    refine ⟨ff.1,ff.2.1,?_⟩
    intro i hi
    obtain_dep ⟨p,hp,ip⟩ := sec.1.2.2 _ hi
    obtain_dep ⟨x,hx,px⟩ := fg.2.2 _ hp
    exact ⟨x,hx,send _ _ _ ip px⟩
  exact complete_leg Z stage oc pr sec source comp valid

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
