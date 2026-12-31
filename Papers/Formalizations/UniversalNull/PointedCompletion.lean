import YesMetaZFC.Model.Forcing.Boolean.PrincipalGraph
import Formalizations.UniversalNull.Cylinder

/-! Positive Boolean values labelled in a fibre. The principal graph is internal even when the rectangle order is not separative. -/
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
open Insertion Forest
variable {Φ Ψ Λ : M.Domain} (oc : Cond_order_d M C K C)

variable (M : Structure.{u}) in
set_predicate OpensOn_d / opensOn_m (C K u R Φ) in M :=
  ⟪(∀ a ∈ u, ∃ X, entry_sat_l(a,X,Φ)) ∧
    (∀ a X, entry_sat_l(a,X,Φ) → a ∈ u ∧ ropen_sat_l(C,K,C,X) ∧ ∃ c, c ∈ X) ∧
    (∀ X, ropen_sat_l(C,K,C,X) → (∃ c, c ∈ X) → ∃ a, entry_sat_l(a,X,Φ)) ∧
    (∀ a b X, entry_sat_l(a,X,Φ) → entry_sat_l(b,X,Φ) → Formula.satisfies_extensionalEq_iff_eq(a,b)) ∧
    ∀ a b X Y, entry_sat_l(a,X,Φ) → entry_sat_l(b,Y,Φ) → (entry_sat_l(a,b,R) ↔ X ⊆ Y)⟫

include Z in
theoremₛ opens_on (reg : Regular_d M C K A T z) (part : PositivePart_d M A T z D V)
    (bij : M.IsSetBijectionFromTo pairs Φ u D)
    (order : ∀ a b X Y, ent a X Φ → ent b Y Φ → (ent a b R ↔ ent X Y V)) :
    OpensOn_d M C K u R Φ := by
  have pos a X (ax : ent a X Φ) := (part.1 _).mp (bij.1.1.output_mem_of_pairMember ax)
  refine ⟨fun a ha => (bij.1.1.2.2 a ha).imp fun _ h => h.2,?_,?_,bij.1.2,?_⟩
  · intro a X ax
    refine ⟨bij.1.1.input_mem_of_pairMember ax,(reg.1 X).mp (pos _ _ ax).1,?_⟩
    apply Classical.byContradiction
    intro none
    apply (pos _ _ ax).2
    exact Z.1.eq_of_same_members _ _ fun c =>
      ⟨fun h => (none ⟨c,h⟩).elim,fun h => (reg.2.1 c h).elim⟩
  · rintro X op ⟨c,h⟩
    have xd := (part.1 _).mpr ⟨(reg.1 X).mpr op,fun e => reg.2.1 c (e ▸ h)⟩
    exact (bij.2 X xd).imp fun _ a => a.2
  intro a b X Y ax by'
  have xd := bij.1.1.output_mem_of_pairMember ax
  have yd := bij.1.1.output_mem_of_pairMember by'
  exact (order _ _ _ _ ax by').trans ⟨fun le =>
    ((reg.2.2 _ _).mp ((part.2 _ _).mp le).2.2).2.2,fun sub =>
    (part.2 _ _).mpr ⟨xd,yd,(reg.2.2 _ _).mpr ⟨(pos _ _ ax).1,(pos _ _ by').1,sub⟩⟩⟩

variable (coding : OpensOn_d M C K u R Φ)
include Z oc coding in
theoremₛ principal_labels :
    ∃ W, fn W C u ∧ ∀ x a, ent x a W ↔ M.mem x C ∧ ∃ X, ent a X Φ ∧ Rpr_d C K C x X := by
  obtainₛ W,fw,read := ⟪x ∈ C ↦ a ∈ u | ∃ X, entry_sat_l(a,X,Φ) ∧ rpr_sat_l(C,K,C,x,X)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨X,op,mem,least⟩ := ropen_condition_l zf oc hx (proper Z hx)
    obtain_dep ⟨a,ax⟩ := coding.2.2.1 X op ⟨x,mem⟩
    exact ⟨a,X,ax,op,mem,least⟩
  case unique =>
    rintro _ _ a b ⟨X,ax,pr⟩ ⟨Y,by',pr'⟩
    obtain rfl := pr.unique_l zf pr'
    exact coding.2.2.2.1 a b X ax by'
  case bound =>
    rintro _ _ _ ⟨X,ax,_⟩
    exact (coding.2.1 _ _ ax).1
  exact ⟨W,fw,read⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
