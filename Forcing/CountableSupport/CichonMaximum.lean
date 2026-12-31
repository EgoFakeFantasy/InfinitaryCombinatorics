import MaximumBuild
import YesMetaZFC.Model.SetTheory.CountableGround
import MaximumModel

/-! Cichoń’s maximum. Model existence and syntax-level consistency in the YesMetaZFC proof system. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
variable {θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ : M.Domain}
include Z in
/-- Realization works over any externally enumerable ground, with the
ground's own natural numbers, cardinals and forcing names. -/
theoremₛ ccc_extension (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {σ : Sentence} (proof : Derives ZFC (cccBuild σ)) :
    ∃ N : Structure.{u}, N.Models (Values.withSentence σ) := by
  have sat := FirstOrderSemantics.sound_l Z proof
  rw [Structure.satisfiesSentence_iff] at sat
  obtain_dep ⟨_,D,V,b,_,O,_,hb,_,force⟩ :=
    (cccBuild_sat_l σ pairs Z.1 (Definable.nilEnv (enum 0))).mp (sat (fun _ => enum 0))
  have ne := nz Z hb
  obtain_dep ⟨H,gen,gb⟩ := internal_generic_l O enum onto hb ne
  have ez := preserves_zfc_l O Z gen
  refine ⟨extension_l M zf D V D H,ez.1,fun s hs => ?_⟩
  rcases hs with ax | eq
  · exact ez.2 s ax
  subst s
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (forcing_closed_truth_l zf O gen σ.formula σ.freeClosed
    (Definable.nilEnv D) ⟨Fin.elim0,f⟩ (fun i => Fin.elim0 i)).mp ⟨b,gb,force b hb ne⟩

/-- Syntactic consistency transfer via the Henkin ground. -/
theoremₛ ccc_relative {σ : Sentence} (proof : Derives ZFC (cccBuild σ)) (h : Consistent ZFC) :
    Consistent (Values.withSentence σ) := by
  have eq : Values.withSentence Axioms.extensionality = ZFC := by
    funext s
    apply propext
    exact ⟨fun hs => hs.elim id (fun e => e.symm ▸ (show ZFC Axioms.extensionality from .zf .extensionality)),Or.inl⟩
  obtain_dep ⟨N,n,e,onto⟩ := ground_of_consistency (σ := Axioms.extensionality) (eq.symm ▸ h)
  rw [eq] at n
  obtain_dep ⟨_,model⟩ := ccc_extension n e onto proof
  exact FirstOrderSemantics.consistent_l model

theoremₛ maximum_relative : Consistent ZFC → Consistent (Values.withSentence maximum) :=
  ccc_relative derives_maximum

theoremₛ maximumAleph_relative : Consistent ZFC → Consistent (Values.withSentence maximumAleph) :=
  ccc_relative derives_maximumAleph

/-- Concrete model in the Lean metatheory, starting from the upstream
small graph model. The construction itself uses no well-foundedness. -/
theoremₛ maximum_model :
    ∃ N : Structure.{1}, N.Models (Values.withSentence maximumAleph) := by
  obtain_dep ⟨M,z,_,e,onto⟩ := countable_ground_l
  exact ccc_extension z e onto derives_maximumAleph

theoremₛ maximumAleph_consistent : Consistent (Values.withSentence maximumAleph) := by
  obtain_dep ⟨_,model⟩ := maximum_model
  exact FirstOrderSemantics.consistent_l model

theoremₛ maximum_consistent : Consistent (Values.withSentence maximum) := by
  obtain_dep ⟨M,z,_,e,onto⟩ := countable_ground_l
  obtain_dep ⟨_,model⟩ := ccc_extension z e onto derives_maximum
  exact FirstOrderSemantics.consistent_l model

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
