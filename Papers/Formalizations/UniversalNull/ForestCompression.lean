import Formalizations.UniversalNull.UniformHits
import Formalizations.UniversalNull.LocalCompression

/-! Compression at every clopen region of one key in the initial forest. -/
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
open Forest Insertion Samples
open RandomInput BooleanZF
open Prefix


variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate ForestCompression_d / forestCompression_m () bound in M using Λ :=
  ⟪∀ w P X T₁ R₁ b₁ D₁ V₁ A₁ S₁ z F₁ G₁ Γ U₁ B R b K H A T t W C S c f D V F E k Ψ Φ I J,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Forest.system_sat_l(w,P,X,T₁,R₁,b₁,D₁,V₁) → cond_order_sat_l(D₁,V₁,D₁) →
    Forest.regular_sat_l(D₁,V₁,A₁,S₁,z) → Prefix.family_sat_l(w,P,X,F₁) →
    Prefix.acts_sat_l(w,P,D₁,V₁,A₁,S₁,F₁,G₁,Γ) → Support.action_sat_l(A₁,S₁,G₁,U₁) →
    BooleanZF.cba_sat_l(A₁,S₁,z) → positivePart_sat_l(A₁,S₁,z,B,R) →
    randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I,J) → compresses_sat_l(w,P,B,D,V,Φ,Ψ,I,Γ)⟫

variable {Γ Ψ Φ S₁ G₁ F₁ U₁ : M.Domain}

include hw py in
theoremₛ compress_of_runs (act : fn Γ F₁ G₁) (group : Support.Action_d pairs A₁ S₁ G₁ U₁)
    (alg : Cba_d pairs A₁ S₁ z) (pos : PositivePart_d M A₁ S₁ z B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (runs : ∀ q, M.mem q B → ∃ r, M.mem r B ∧ ∃ n, M.mem n w ∧
      UniformRun_d pairs w P A₁ S₁ F₁ G₁ Γ q r n) : Compresses_d pairs w P B D V Φ Ψ I Γ := by
  intro q hq i hi U cu ne d hd
  obtain_dep ⟨a,au⟩ := ne
  obtain_dep ⟨r,hr,n,hn,run⟩ := runs q hq
  obtain_dep ⟨l,hl,dec⟩ := cu.2
  obtain_dep ⟨j,hj,nj,lj⟩ := join_nat Z hw hn hl
  have du : Decided_d M P U j := fun x hx y hy ag => dec x hx y hy (trim lj ag)
  obtain_dep ⟨K₀,si,hk⟩ := hw.1.2 i hi
  obtain_dep ⟨Y,sel,key⟩ := select_clopen Z si.predecessor_mem cu du
  obtain_dep ⟨s,hs,ds,m,hm,sum,jm,L,small,src,remn,δ,t',ht,ja,inj,tgt,uni⟩ :=
    run _ hk _ hj nj Y sel d hd
  have kept := retained_cover Z hw py cu au du hj si.predecessor_mem sel key hs ds sum jm src remn
  obtain_dep ⟨N,hN,lay⟩ := layout Z hw hk hm (fun _ h => h) src P
  obtain_dep ⟨O,o,e,grid⟩ := bits Z hw small
  obtain_dep ⟨Γ',cut⟩ := local_graph Z w P Y Γ
  refine ⟨m,hm,L,O,o,e,Γ',small,⟨N,hN,lay⟩,grid,kept,?_,
    uniform_hits Z hw py stage alg pos part act group hq hr
      hm jm sel src grid small hN lay ht ja inj.1 tgt uni cut⟩
  intro σ γ sg
  obtain ⟨edge,idle⟩ := (cut _ _).mp sg
  exact ⟨edge,fun k hk x hx no => idle k hk x hx fun h => no ((key k x).mp h)⟩

theoremₛ forest_compression : ForestCompression_d pairs := by
  intro w P X T₁ R₁ b₁ D₁ V₁ A₁ S₁ z F₁ G₁ Γ U₁ B R b K H A T t W C S c f D V F E k Ψ Φ I J
    hw py sys ord reg fam act group alg pos stage part
  apply compress_of_runs Z hw py act.1 group alg pos stage part
  intro q hq
  obtain ⟨qa,nq⟩ := (pos.1 q).mp hq
  obtain_dep ⟨r,ra,nr,_,n,hn,run⟩ :=
    uniformForest_in_model Z w P X T₁ R₁ b₁ D₁ V₁ A₁ S₁ z F₁ G₁ Γ
      hw py sys ord reg fam act q qa nq
  exact ⟨r,(pos.1 _).mpr ⟨ra,nr⟩,n,hn,run⟩

def forestCompression : Sentence := ⟨forestCompression_m,forestCompression_m_freeClosed⟩

theoremₛ derives_forestCompression : Derives ZFC forestCompression := by
  apply Values.derive_on_countable_grounds
  intro N z _ _ η
  exact (forestCompression_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (forest_compression z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
