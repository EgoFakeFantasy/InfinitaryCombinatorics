import Formalizations.UniversalNull.ResponseDensity
import Formalizations.UniversalNull.ProtectTube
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

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate TopReading_d / topReading_m (B R C D V z f J Φ) in M using I₀ :=
  ⟪B ⊆ f ∧ Formula.satisfies_isFunctionFromTo_iff(Φ,f,D) ∧
    (∀ p X, entry_sat_l(p,X,Φ) → ¬ Formula.satisfies_extensionalEq_iff_eq(X,z)) ∧
    (∀ X ∈ D, ¬ Formula.satisfies_extensionalEq_iff_eq(X,z) → ∃ p, entry_sat_l(p,X,Φ)) ∧
    (∀ p q X Y, entry_sat_l(p,X,Φ) → entry_sat_l(q,Y,Φ) →
      (entry_sat_l(p,q,J) ↔ entry_sat_l(X,Y,V))) ∧
    (∀ p ∈ B, ∀ q ∈ B, entry_sat_l(p,q,R) ↔ entry_sat_l(p,q,J)) ∧
    ∀ p ∈ B, ∀ X, entry_sat_l(p,X,Φ) → ∀ x ∈ C, ∀ q ∈ B,
      entry_sat_l(q,p,R) → (∃ s, kpair_sat_l(x,q,s)) → x ∈ X⟫
end

variable (rd : TopReading_d pairs B R C D V z f J Φ)
local_alias "ff" => rd.2.1
local_alias "ontoD" => rd.2.2.2.1
local_alias "orderD" => rd.2.2.2.2.1
local_alias "leB" => rd.2.2.2.2.2.1
local_alias "inD" => rd.2.2.2.2.2.2

include rd in
theoremₛ read_response (sub : M.MemberSubset U f) (px : ent p X Φ) :
    Says_d M U J H i m p ↔ Response_d M V U Φ H i m X := by
  constructor
  · rintro ⟨u,hu,pu,ans⟩
    obtain_dep ⟨Y,_,uy⟩ := (ff).2.2 u (sub _ hu)
    exact ⟨u,hu,ans,Y,uy,((orderD) _ _ _ _ px uy).mp pu⟩
  rintro ⟨u,hu,ans,Y,uy,xy⟩
  exact ⟨u,hu,((orderD) _ _ _ _ px uy).mpr xy,ans⟩

include big reg rd in
theoremₛ common_response (hy : M.mem Y D) (px : ent p X Φ)
    (hq : M.mem q B) (common : CommonBelow_d M B R X Y q) :
    ∃ r, M.mem r f ∧ ent r p J ∧ ent r q J ∧ ∃ y, ent r y Φ ∧ ent y Y V := by
  obtain_dep ⟨x,xx,xy,a,ha,aq,s,xa⟩ := common
  have xc := (((reg.1 Y).mp hy).1 _ xy).1
  obtain_dep ⟨L,op,xl,minL⟩ := ropen_condition_l zf big xc (proper Z xc)
  have ld := (reg.1 L).mpr op
  have nz : L ≠ z := fun e => reg.2.1 _ (e ▸ xl)
  obtain_dep ⟨r,rl⟩ := (ontoD) L ld nz
  obtain_dep ⟨Q,hd,qq⟩ := (ff).2.2 q (rd.1 q hq)
  have low {u} (hu : M.mem u D) (xu : M.mem x u) :=
    (reg.2.2 L u).mpr ⟨ld,hu,minL u ((reg.1 u).mp hu) xu⟩
  exact ⟨r,(ff).input_mem_of_pairMember rl,
    ((orderD) _ _ _ _ rl px).mpr (low ((ff).output_mem_of_pairMember px) xx),
    ((orderD) _ _ _ _ rl qq).mpr (low hd ((inD) q hq Q qq x xc a ha aq ⟨s,xa⟩)),
    L,rl,low hy xy⟩

variable (sub : M.MemberSubset U f)
    (dense : ∀ r, M.mem r f → ent r p J → ∀ i, M.mem i w →
      ∃ s, M.mem s f ∧ ent s r J ∧ ∃ n, M.mem n w ∧ Says_d M U J H i n s)
include big reg alg rd sub dense in
theoremₛ bounded_response (hi : M.mem i w) (px : ent p X Φ) (hq : M.mem q B)
    (lim : LimitAt_d M w D V z U Φ H i n Y)
    (common : CommonBelow_d M B R X Y q) :
    ∃ r, M.mem r f ∧ ent r p J ∧ ent r q J ∧ ∃ m, M.mem m w ∧
      M.MemberSubset m n ∧ Says_d M U J H i m r := by
  obtain_dep ⟨r,hr,rp,rq,y,ry,yy⟩ := common_response Z big reg rd lim.1 px hq common
  obtain_dep ⟨s,hs,sr,m,hm,ans⟩ := dense r hr rp i hi
  obtain_dep ⟨a,ha,sa⟩ := (ff).2.2 s hs
  have ay := ((orderD) _ _ _ _ sa ry).mp sr
  have hy := (ff).output_mem_of_pairMember ry
  have tr := alg.order.trans
  obtain_dep ⟨d,hd,nd,da,j,hj,jn,yes⟩ := lim.2.1 a ha (rd.2.2.1 _ _ sa)
    (tr _ _ _ ha hy lim.1 ay yy) ⟨m,hm,(read_response Z rd sub sa).mp ans⟩
  obtain_dep ⟨t,td⟩ := (ontoD) d hd nd
  have below {u} (hu : M.mem u f) (ru : ent r u J) : ent t u J := by
    obtain_dep ⟨L,hl,ul⟩ := (ff).2.2 u hu
    exact ((orderD) _ _ _ _ td ul).mpr
      (tr d y L hd hy hl (tr d a y hd ha hy da ay) (((orderD) _ _ _ _ ry ul).mp ru))
  exact ⟨t,(ff).input_mem_of_pairMember td,below ((ff).input_mem_of_pairMember px) rp,
    below (rd.1 q hq) rq,j,hj,jn,(read_response Z rd sub td).mpr yes⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
