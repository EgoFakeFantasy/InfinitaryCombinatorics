import Formalizations.UniversalNull.IdleGroup
import Formalizations.UniversalNull.FibreOrbit
import Formalizations.UniversalNull.DominantCell

/-! A negative test for a fixed event can already be forced on the orbit projection of the prefix condition. -/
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
variable (new : IdleGroup_d pairs B R b C H D V G F Ψ)
    (fixed : Action_d pairs D V F Q)
    (hy : M.mem Y D)
local_alias "rejects" => fun u p => ¬ HasMajority_d M B R b w Y u p

include ord in
theoremₛ rejection_down (hp : M.mem p B) (hq : M.mem q B) (qp : ent q p R)
    (no : rejects U p) : rejects U q := by
  rintro ⟨r,hr,rq,t⟩
  exact no ⟨r,hr,ord.trans r q p hr hq hp rq qp,t⟩

include hw py enum onto ord top names pool step reg base act part idle new fixed in
theoremₛ fixed_rejection (inv : M.mem Y Q) (cu : Clopen_d M w P U)
    (hp : M.mem p B) (no : rejects U p) :
    ∃ r, M.mem r B ∧ M.mem r E ∧ ent p r R ∧ rejects U r := by
  obtain_dep ⟨r,hr,hb,pr,cover⟩ := spread Z base act part (fun x h _ => h) _ hp
  refine ⟨r,hb,hr,pr,?_⟩
  rintro ⟨q,hq,qr,yes⟩
  obtain_dep ⟨g,hg,u,hu,pu,d,dq,du⟩ := cover q hq qr
  obtain_dep ⟨h,hh,gh⟩ := new.1.2.2 _ hg
  obtain_dep ⟨_,k,aut,fix,rev,diag⟩ := (new.2.2 _ _).mp gh
  obtain_dep ⟨v,dv⟩ := aut.total d dq.1
  have up := (rev u p).mpr ⟨hu,pu⟩
  have witness := witness_down ord hq dq.1 dq.2.2 yes
  exact no ⟨v,(aut.domain _ _ dv).2,(aut.order _ _ _ _ dv up).mp du,
    (idle_majority Z hw py enum onto ord top names pool step reg idle aut fix diag cu
      (((fixed.2.2.2.2 _).mp inv).2 _ hh) dv).mp witness⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
