import Formalizations.UniversalNull.IdleMotion
import Formalizations.UniversalNull.GroupImage
import Formalizations.UniversalNull.RandomReplies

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
open RandomInput Prefix Support
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)

variable {Φ Ψ Λ : M.Domain}
variable {g₀ g₁ g₂ g₃ h₀ h₁ h₂ h₃ z₀ k₃ : M.Domain}
variable (base : BooleanZF.Cba_d pairs K L z₀) (grp : AutGroup_d M K L G)
    (act : Action_d pairs K L G E) (part : PositivePart_d M K L z₀ B R)
    (idle : IdleFibre_d pairs P B R b A T H)

local_alias "im" => IdleMotion_d pairs B R b C H D V
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate IdleGroup_d / idleGroup_m (B R b C H D V G F Ψ) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(Ψ,G,F) ∧ (∀ h, h ∈ F ↔ ∃ g, entry_sat_l(g,h,Ψ)) ∧
    ∀ g h, entry_sat_l(g,h,Ψ) ↔ g ∈ G ∧ idleMotion_sat_l(B,R,b,C,H,D,V,g,h)⟫

include hw enum onto ord top names pool step big reg base grp act part idle in
theoremₛ idle_group (motion : FibreAut_d M B R A T H) :
    ∃ F Ψ Q, IdleGroup_d pairs B R b C H D V G F Ψ ∧ card F G ∧
      AutGroup_d M D V F ∧ Action_d pairs D V F Q := by
  have lift g (hg : M.mem g G) : ∃ h, im g h :=
    idle_motion Z enum onto ord top names pool step big reg base grp act part motion hg
  have auto {g h} (_ : M.mem g G) (gh : im g h) := idle_order Z gh
  have comp {g₁ g₂ g₃ h₁ h₂ h₃} (_ : M.mem g₁ G) (_ : M.mem g₂ G) (_ : M.mem g₃ G)
      (one : im g₁ h₁) (two : im g₂ h₂) (three : im g₃ h₃)
      (baseComp : Composite_d M g₁ g₂ g₃) {x y u} (xy : ent x y h₁) (yu : ent y u h₂) :=
    idle_comp Z hw enum onto ord top names pool step reg idle one two three baseComp xy yu
  obtainₛ Y,space := ⟪D ⟶ D⟫ using pairs
  obtainₛ Ψ,ff,read := ⟪g ∈ G ↦ h ∈ Y | idleMotion_sat_l(B,R,b,C,H,D,V,g,h)⟫ using pairs
  case unique => exact fun g hg _ _ one two => image_unique Z grp (moved := im) auto lift comp hg one two
  case bound =>
    exact fun g h hg gh => (space h).mpr (aut_bij_l Z.1 (KP.exists_pair kp) (auto hg gh)).1.1
  obtainₛ F,ran := ⟪ranₛ(Ψ)⟫
  have ontoF : fn Ψ G F := by
    refine ⟨ff.1,ff.2.1,?_⟩
    intro g hg
    obtain_dep ⟨h,_,gh⟩ := ff.2.2 g hg
    exact ⟨h,(ran h).mpr ⟨g,gh⟩,gh⟩
  have group := push_group Z grp (moved := im) auto comp ontoF ran
    (fun g h gh => ((read g h).mp gh).2)
  obtainₛ Q,cut := ⟪X ∈ D | ∀ h ∈ F, entry_sat_l(X,X,h)⟫
  exact ⟨F,Ψ,Q,⟨ontoF,ran,read⟩,family_size Z ff ran,group,action_of_group Z group cut⟩

variable (new : IdleGroup_d pairs B R b C H D V G F Ψ)
    (fixed : Action_d pairs D V F Q)
include grp idle new fixed in
theoremₛ idle_lifts (quiet : ∀ u, M.mem u U → ∀ Y, ent u Y Φ → M.mem Y Q) :
    IdleLifts_d pairs P B R b A T C D V G U Φ := by
  intro g hg
  obtain_dep ⟨a,ha,inv⟩ := grp.2.2.1 _ hg
  obtain_dep ⟨h,hf,ah⟩ := new.1.2.2 _ ha
  obtain_dep ⟨_,k,aut,fix,rev,diag⟩ := (new.2.2 _ _).mp ah
  exact ⟨k,H,h,aut,fix,fun p hp q pq => (rev p q).mpr ⟨hp,(inv q p).mpr pq⟩,
    idle,diag,fun u hu Y uy => ((fixed.2.2.2.2 Y).mp (quiet u hu Y uy)).2 _ hf⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
