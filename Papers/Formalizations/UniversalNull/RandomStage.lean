import Formalizations.UniversalNull.StarColumns
import Formalizations.UniversalNull.RandomSampling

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (ord : Cond_order_d M e J e) (hd : M.mem d e) (top : ∀ p, M.mem p e → ent p d J)
    (sm : Regular_d M e J X Y z)
    (base : BooleanZF.Cba_d pairs X Y z)
    (pr : Projection_d pairs C K e J f)
    (proj : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ a, KPair_d M x p a)
    (emb : Embedding_d pairs C f X Y z D V F U)
variable {z₀ : M.Domain}

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate RandomStage_d / randomStage_m (w P e J d X Y z A T t N C K c f D V F U L Λ Φ)
    in M using I₀ :=
  ⟪cond_order_sat_l(e,J,e) ∧ d ∈ e ∧ (∀ q ∈ e, entry_sat_l(q,d,J)) ∧
    Forest.regular_sat_l(e,J,X,Y,z) ∧ BooleanZF.cba_sat_l(X,Y,z) ∧
    RandomInput.factorNames_sat_l(e,J,A,T,t) ∧ name_pool_sat_l(e,A,t,N) ∧
    two_step_sat_l(e,J,e,d,A,T,N,C,K) ∧ cond_order_sat_l(C,K,C) ∧ kpair_sat_l(c,d,t) ∧
    c ∈ C ∧ (∀ p ∈ C, entry_sat_l(p,c,K)) ∧ (ccc_sat_l(w,e,J,e) → ccc_sat_l(w,C,K,C)) ∧
    Insertion.projection_sat_l(C,K,e,J,f) ∧
    (∀ p q, entry_sat_l(p,q,f) ↔ p ∈ C ∧ ∃ h, kpair_sat_l(p,q,h)) ∧
    Forest.regular_sat_l(C,K,D,V,z) ∧ BooleanZF.cba_sat_l(D,V,z) ∧
    embedding_sat_l(C,f,X,Y,z,D,V,F,U) ∧
    RandomInput.evaluates_sat_l(w,P,e,J,d,A,C,D,L,Λ) ∧
    RandomInput.clopenMap_sat_l(w,P,X,z,D,V,F,Λ) ∧
    Formula.satisfies_isFunctionFromTo_iff(Φ,e,D) ∧ stageColumns_sat_l(e,J,f,D,Φ) ∧
    ∀ r Z, entry_sat_l(r,Z,Φ) ↔ r ∈ e ∧ ∃ Q, rpr_sat_l(e,J,e,r,Q) ∧ entry_sat_l(Q,Z,F)⟫

include hw py ord hd top sm base in
theoremₛ random_stage (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ A T t N C K c f D V F U L Λ Φ, RandomStage_d pairs w P e J d X Y z A T t N C K c f D V F U L Λ Φ := by
  obtain_dep ⟨A,T,t,N,C,K,c,f,D,V,F,U,L,Λ,names,pool,step,dst,cp,hc,high,ccc,pr,proj,reg,alg,emb,
    eval,map⟩ := sampling_in_model Z enum onto w P e J d X Y z hw py ord hd top sm base
  obtain_dep ⟨Φ,ff,col,read⟩ := star_columns Z ord hd top sm pr emb
  exact ⟨A,T,t,N,C,K,c,f,D,V,F,U,L,Λ,Φ,ord,hd,top,sm,base,names,pool,step,dst,cp,hc,high,
    ccc,pr,proj,reg,alg,emb,eval,map,ff,col,read⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
