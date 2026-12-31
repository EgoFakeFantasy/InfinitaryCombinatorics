import Formalizations.UniversalNull.PartAdjunction
import Formalizations.UniversalNull.FibrePrincipal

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
open Forest Insertion
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}
variable {Δ Γ Λ Φ Ψ Ξ Θ z₀ z₁ : M.Domain}

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate OpenPart_d / openPart_m (C S A R z U T F) in M using I₀ :=
  ⟪Forest.regular_sat_l(C,S,A,R,z) ∧ BooleanZF.cba_sat_l(A,R,z) ∧ positivePart_sat_l(A,R,z,U,T) ∧
    Formula.satisfies_isFunctionFromTo_iff(F,C,U) ∧ ∀ p x, entry_sat_l(p,x,F) → rpr_sat_l(C,S,C,p,x)⟫

set_predicate BooleanStage_d / booleanStage_m (D V) in M using I₀ :=
  ⟪∃ K L o, BooleanZF.cba_sat_l(K,L,o) ∧ positivePart_sat_l(K,L,o,D,V)⟫
end

theoremₛ open_part (oc : Cond_order_d M C S C) :
    ∃ A R z U T F, OpenPart_d pairs C S A R z U T F := by
  obtain_dep ⟨A,R,z,fam,empty,ord,big⟩ := ropen_completion_l zf oc
  have ro : Regular_d M C S A R z := ⟨fam,empty,ord⟩
  obtain_dep ⟨U,T,raw⟩ := positive_part Z A R z
  obtain_dep ⟨F,ff,law⟩ := principal_table Z oc ro
  refine ⟨A,R,z,U,T,F,ro,big,raw,⟨ff.1,ff.2.1,?_⟩,law⟩
  intro p hp
  obtain_dep ⟨x,hx,px⟩ := ff.2.2 _ hp
  exact ⟨x,(raw.1 _).mpr ⟨hx,fun eq => empty p (eq ▸ (law _ _ px).2.1)⟩,px⟩

variable (stage : OpenPart_d pairs C S A R z U T F)
include stage

theoremₛ open_part_order : Cond_order_d M U T U :=
  part_order Z stage.2.1 (fun _ h => h) stage.2.2.1

theoremₛ open_part_top (hp : M.mem p C) : M.mem C U ∧ ∀ x, M.mem x U → ent x C T := by
  obtain ⟨_,hc,top⟩ := positive_opens Z hp stage.1 stage.2.1 stage.2.2.1.1
  exact ⟨hc,fun _ hx => (stage.2.2.1.2 _ _).mpr ⟨hx,hc,top _ hx⟩⟩

theoremₛ open_part_dense (hx : M.mem x U) : ∃ p y, ent p y F ∧ ent y x T := by
  obtain ⟨xa,nx⟩ := (stage.2.2.1.1 _).mp hx
  obtain_dep ⟨p,px⟩ := nonempty_open Z stage.1 nx
  have op := (stage.1.1 _).mp xa
  obtain_dep ⟨y,hy,py⟩ := stage.2.2.2.1.2.2 _ (op.1 _ px).1
  have ya := ((stage.2.2.1.1 _).mp hy).1
  exact ⟨p,y,py,(stage.2.2.1.2 _ _).mpr ⟨hy,hx,(stage.1.2.2 _ _).mpr
    ⟨ya,xa,(stage.2.2.2.2 _ _ py).2.2 _ op px⟩⟩⟩

theoremₛ open_part_le (px : ent p x F) (hy : M.mem y A) : ent x y R ↔ M.mem p y := by
  have pr := stage.2.2.2.2 _ _ px
  have hx := ((stage.2.2.1.1 _).mp (stage.2.2.2.1.output_mem_of_pairMember px)).1
  exact ⟨fun xy => ((stage.1.2.2 _ _).mp xy).2.2 _ pr.2.1,fun py =>
    (stage.1.2.2 _ _).mpr ⟨hx,hy,pr.2.2 _ ((stage.1.1 _).mp hy) py⟩⟩

theoremₛ open_part_empty (old : Cond_order_d M D V D) :
    ∃ B W, Regular_d M D V B W z ∧ BooleanZF.Cba_d pairs B W z := by
  obtain_dep ⟨B,W,o,fam,empty,ord,small⟩ := ropen_completion_l zf old
  obtain rfl := Z.1.eq_of_same_members z o fun x =>
    ⟨fun h => (stage.1.2.1 x h).elim,fun h => (empty x h).elim⟩
  exact ⟨B,W,⟨fam,empty,ord⟩,small⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
