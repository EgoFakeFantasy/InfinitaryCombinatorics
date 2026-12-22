import Formalizations.UniversalNull.InputPath
import Formalizations.UniversalNull.GridMotion
import Formalizations.UniversalNull.LabelAction

/-! Intertwining two input actions reduces to checking the columns and the clopen events. The equalizer is complete even for arbitrary new sections. -/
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
open Prefix Forest Insertion
open Support
variable (cart : prod X w P) (fam : Family_d pairs w P X F)
variable {Γ Δ Φ Ψ π Γ₁ Γ₂ Δ₁ Δ₂ G₁ G₂ Q₁ Q₂ : M.Domain}
    {f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ h₃ : M.Domain}

open BooleanZF
variable (gen : IdleGenerated_d pairs B K Φ D V z Ψ D)
    (alg : Cba_d pairs D V z) (big : Cba_d pairs Y T o)
    (path : Cbh_d pairs D V z Y T o Δ)
    (first : Aut_d M D V D a) (last : Aut_d M Y T Y b)

theoremₛ complete_motion (base : Cba_d pairs D V z) (aut : Aut_d M D V D a) :
    Cbh_d pairs D V z D V z a :=
  base.order_iso_l pairs base.toBoolean_d (aut_bij_l Z.1 (KP.exists_pair kp) aut)
    (fun _ _ _ _ ax by' => (aut.order _ _ _ _ ax by').symm)

include gen alg big path first last in
theoremₛ input_conjugacy
    (cols : ∀ p x, ent p x Φ → ∃ y i j, ent x y a ∧ ent x i Δ ∧ ent y j Δ ∧ ent i j b)
    (evs : ∀ U x, ent U x Ψ → ∃ y i j, ent x y a ∧ ent x i Δ ∧ ent y j Δ ∧ ent i j b) :
    Equivariant_d M Δ a b := by
  have left := complete_motion Z alg first
  have right := complete_motion Z big last
  obtain_dep ⟨F,ff,fg⟩ := compose_graph Z left path
  obtain_dep ⟨G,gg,gh⟩ := compose_graph Z path right
  have hf := compose_complete Z left path fg ff
  have hg := compose_complete Z path right gh gg
  have same x (witness : ∃ y i j, ent x y a ∧ ent x i Δ ∧ ent y j Δ ∧ ent i j b) v
      (xv : ent x v F) : ent x v G := by
    obtain_dep ⟨y,i,j,xy,xi,yj,ij⟩ := witness
    exact ff.1.2 _ _ _ ((fg _ _).mpr ⟨y,xy,yj⟩) xv ▸ (gh _ _).mpr ⟨i,xi,ij⟩
  have eq := rigid_input Z gen big hf hg
    (fun p x px => same x (cols _ _ px)) (fun U x ux => same x (evs _ _ ux))
  subst G
  intro x y i j xy xi yj
  obtain_dep ⟨k,xk,kj⟩ := (gh _ _).mp ((fg x j).mpr ⟨y,xy,yj⟩)
  exact path.function.1.2 _ _ _ xk xi ▸ kj

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
