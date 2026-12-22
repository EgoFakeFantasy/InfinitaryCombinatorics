import Formalizations.UniversalNull.RandomMark
import Formalizations.UniversalNull.RandomSampling

/-! One full random extension, with its clopen evaluation, works at once
for all old group actions and for all marks witnessed by each action. -/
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
open Guardrail.Prediction

variable (J₀ : kpair_convention_l.Interpretation M) in
set_predicate RandomFast_d / randomFast_m () bound in M using J₀ :=
  ⟪∀ w P K L o B R b, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    BooleanZF.cba_sat_l(K,L,o) → positivePart_sat_l(K,L,o,B,R) →
    b ∈ B → (∀ p ∈ B, entry_sat_l(p,b,R)) →
    ∃ K' L' z A T t W C S x f D V F Y k l j I J Φ H,
      regular_sat_l(B,R,K',L',z) ∧ BooleanZF.cba_sat_l(K',L',z) ∧
      factorNames_sat_l(B,R,A,T,t) ∧ name_pool_sat_l(B,A,t,W) ∧ two_step_sat_l(B,R,B,b,A,T,W,C,S) ∧
      cond_order_sat_l(C,S,C) ∧ kpair_sat_l(x,b,t) ∧ x ∈ C ∧ (∀ y ∈ C, entry_sat_l(y,x,S)) ∧
      (ccc_sat_l(w,B,R,B) → ccc_sat_l(w,C,S,C)) ∧
      projection_sat_l(C,S,B,R,f) ∧ (∀ u p, entry_sat_l(u,p,f) ↔ u ∈ C ∧ ∃ s, kpair_sat_l(u,p,s)) ∧
      regular_sat_l(C,S,D,V,z) ∧ BooleanZF.cba_sat_l(D,V,z) ∧ embedding_sat_l(C,f,K',L',z,D,V,F,Y) ∧
      evaluates_sat_l(w,P,B,R,b,A,C,D,k,l) ∧ clopenMap_sat_l(w,P,K',z,D,V,F,l) ∧
      columnMap_sat_l(K,L,o,D,V,z,f,j) ∧ topReading_sat_l(B,R,C,D,V,z,I,J,Φ) ∧
      Formula.satisfies_isInjectionFromTo_iff(Φ,I,D) ∧
      (∀ p ∈ B, ∀ X, entry_sat_l(p,X,j) ↔ entry_sat_l(p,X,Φ)) ∧
      (∀ u v, entry_sat_l(u,v,J) → u ∈ I ∧ v ∈ I) ∧ idleFibre_sat_l(P,B,R,b,A,T,H) ∧
      ∀ G E, autGroup_sat_l(K,L,G) → action_sat_l(K,L,G,E) →
        randomMark_sat_l(w,B,R,b,C,H,D,V,K,L,o,j,I,J,Φ,G,E)⟫

theoremₛ random_fast_in_model (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    RandomFast_d pairs := by
  intro w P K L o B R b hw py base part hb top
  have ord := part_order Z base (fun _ h => h) part
  obtain_dep ⟨K',L',z,fam,zero,order,src⟩ := ropen_completion_l zf ord
  have old : Regular_d M B R K' L' z := ⟨fam,zero,order⟩
  obtain_dep ⟨A,T,t,W,C,S,x,f,D,V,F,Y,k,l,names,pool,step,big,bt,hx,top',chain,pr,proj,
    reg,alg,emb,ev,map⟩ := sampling_in_model Z enum onto w P B R b K' L' z hw py ord hb top old src
  obtain_dep ⟨j,col⟩ := column_map Z base part old pr reg emb
  obtain_dep ⟨I,J,Φ,rd,inj,same,rel⟩ := column_labels Z part col proj
  obtain_dep ⟨H,idle,motion⟩ := idle_fibre Z hw py enum onto ord top names hb
  refine ⟨K',L',z,A,T,t,W,C,S,x,f,D,V,F,Y,k,l,j,I,J,Φ,H,old,src,names,pool,step,big,bt,
    hx,top',chain,pr,proj,reg,alg,emb,ev,map,col,rd,⟨rd.2.1,inj⟩,same,rel,idle,?_⟩
  intro G E grp act
  exact random_mark Z hw py enum onto ord top names pool step big reg alg base grp act part idle
    col proj rd same motion

def randomFast : Sentence := ⟨randomFast_m,randomFast_m_freeClosed⟩

theoremₛ derives_randomFast : Derives ZFC randomFast := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (randomFast_sat_l (pairing z) z.1 (ZFC.models_zf_l z) η).mpr
    (random_fast_in_model z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
