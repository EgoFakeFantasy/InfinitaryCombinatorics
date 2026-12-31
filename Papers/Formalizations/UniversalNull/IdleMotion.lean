import Formalizations.UniversalNull.ActionGeneration
import Formalizations.UniversalNull.FibreOrbit
import Formalizations.UniversalNull.IdleFibre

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

variable (I₀ : kpair_convention_l.Interpretation M) in
/-- A regular-open lift pulls sections back. Restrict the inverse
automorphism on the base to make the resulting action covariant. -/
set_predicate IdleMotion_d / idleMotion_m (B R b C H D V g h) in M using I₀ :=
  ⟪∃ k, aut_sat_l(B,R,B,k) ∧ entry_sat_l(b,b,k) ∧
    (∀ x y, entry_sat_l(x,y,k) ↔ x ∈ B ∧ entry_sat_l(y,x,g)) ∧
    RandomInput.diagonal_sat_l(B,R,C,k,H,D,V,h)⟫

local_alias "im" => IdleMotion_d pairs B R b C H D V

theoremₛ idle_order (one : im g h) : Aut_d M D V D h := by
  obtain_dep ⟨_,_,_,_,diag⟩ := one
  refine aut_of_bij_l Z.1 (KP.exists_pair kp) diag.1 diag.2.1 ?_
  exact fun x y xy => iff_of_false (proper Z (diag.1.1.1.input_mem_of_pairMember xy))
    (proper Z (diag.1.1.1.output_mem_of_pairMember xy))

include enum onto ord top names pool step big reg base grp act part in
theoremₛ idle_motion (motion : FibreAut_d M B R A T H) (hg : M.mem g G) :
    ∃ h, im g h := by
  obtain_dep ⟨l,hl,inv⟩ := grp.2.2.1 g hg
  obtain_dep ⟨k,aut,fix,sub⟩ := positive_action Z base act part step.base top hl
  obtain_dep ⟨h,diag⟩ := diagonal_lift Z enum onto ord top names pool step aut motion big reg
  refine ⟨h,k,aut,fix,?_,diag⟩
  intro x y
  constructor
  · intro xy
    have hx := (aut.domain _ _ xy).1
    obtain_dep ⟨u,xu⟩ := (grp.1 l hl).total _ ((part.1 x).mp hx).1
    exact ⟨hx,(aut.functional x u y (sub x hx _ xu) xy) ▸ (inv _ _).mp xu⟩
  exact fun h => sub x h.1 y ((inv x y).mpr h.2)

include hw enum onto ord top names pool step reg idle in
theoremₛ idle_comp (one : im g₁ h₁) (two : im g₂ h₂) (three : im g₃ h₃)
    (baseComp : Composite_d M g₁ g₂ g₃) (xy : ent x y h₁) (yu : ent y u h₂) :
    ent x u h₃ := by
  obtain_dep ⟨k₁,a₁,fix,r₁,d₁⟩ := one
  obtain_dep ⟨k₂,a₂,_,r₂,d₂⟩ := two
  obtain_dep ⟨k₃,_,_,r₃,d₃⟩ := three
  obtain_dep ⟨l,d,ff,id,cf,named⟩ := idle
  have base' p r : ent p r k₃ ↔ ∃ q, ent p q k₂ ∧ ent q r k₁ := by
    rw [r₃ p r,baseComp r p]
    constructor
    · rintro ⟨hp,q,rq,qp⟩
      have pq := (r₂ _ _).mpr ⟨hp,qp⟩
      exact ⟨q,pq,(r₁ _ _).mpr ⟨(a₂.domain _ _ pq).2,rq⟩⟩
    rintro ⟨q,pq,qr⟩
    exact ⟨(a₂.domain _ _ pq).1,q,((r₁ _ _).mp qr).2,((r₂ _ _).mp pq).2⟩
  have self a c t (ac : ent a c l) (ct : ent c t l) : ent a t l :=
    ((id c t).mp ct).2 ▸ ac
  exact diagonal_product Z enum onto ord top names hw ff ff (admissible_id Z (w := w) ff id).1.2.2.2.1
    self cf cf cf named named named step a₁ a₂ fix base' pool reg d₁ d₂ d₃ xy yu

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
