import Formalizations.UniversalNull.ForestChain
import Formalizations.UniversalNull.RandomSampling

/-! Pass from a positive panel on a Boolean algebra to its positive
order, and from there to the forest and the full two-step iteration. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {I U J F G H K A S z B E Y W L Q : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {N O C Z' E' J' I' L' Q' Y' v u : M.Domain}

theoremₛ label_trials (trials : Trials_d pairs w J H L) (panel : Panel_d pairs A S z J G)
    (pos : Samples.Positive_d pairs w A z L G)
    (part : ∀ x, M.mem x T ↔ M.mem x A ∧ x ≠ z)
    (res : Restricted_d M T S R) : LabelTrials_d pairs w T R J H L G := by
  obtain_dep ⟨_,_,fn,states⟩ := panel
  refine ⟨trials,?_,fun x hx => pos x ((part x).mp hx).1 ((part x).mp hx).2⟩
  intro j hj
  obtain_dep ⟨Y,_,jy⟩ := fn.2.2 j hj
  have base := (states j Y jy).1
  have sub x (hx : M.mem x Y) := (part x).mpr ⟨base.1 x hx,fun eq => base.2.1 (eq ▸ hx)⟩
  refine ⟨Y,⟨sub,fun h => KP.mem_irrefl_d kp T (sub T h),base.2.2.1,?_⟩,?_⟩
  · intro x hx y hy
    obtain_dep ⟨d,hd,dx,dy⟩ := base.2.2.2 x hx y hy
    exact ⟨d,hd,(res d x).mpr ⟨sub d hd,sub x hx,dx⟩,(res d y).mpr ⟨sub d hd,sub y hy,dy⟩⟩
  intro a _
  exact ⟨fun ⟨U,ju,au⟩ => (fn.1.2 j U Y ju jy) ▸ au,fun ay => ⟨Y,jy,ay⟩⟩

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate SamplingChain_d / samplingChain_m () bound in M using K₀ :=
  ⟪∀ w P A S z b J H L G, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    BooleanZF.cba_sat_l(A,S,z) → b ∈ A → ¬ Formula.satisfies_extensionalEq_iff_eq(b,z) →
    (∀ a ∈ A, entry_sat_l(a,b,S)) → trials_sat_l(w,J,H,L) → panel_sat_l(A,S,z,J,G) →
    Samples.positive_sat_l(w,A,z,L,G) →
    ∃ T R X D V K W o p B M₁ t I D₁ V₁,
      (∀ x, x ∈ T ↔ x ∈ A ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,z)) ∧
      restricted_sat_l(T,S,R) ∧ cond_order_sat_l(T,R,T) ∧ labelTrials_sat_l(w,T,R,J,H,L,G) ∧
      system_sat_l(w,P,X,T,R,b,D,V) ∧ cond_order_sat_l(D,V,D) ∧ ccc_sat_l(w,D,V,D) ∧
      regular_sat_l(D,V,K,W,o) ∧ BooleanZF.cba_sat_l(K,W,o) ∧
      (∀ n ∈ w, formatPanel_sat_l(w,P,b,n,D,K,W,o)) ∧
      p ∈ D ∧ (∀ d ∈ D, entry_sat_l(d,p,V)) ∧ RandomInput.factorNames_sat_l(D,V,B,M₁,t) ∧
      name_pool_sat_l(D,B,t,I) ∧ two_step_sat_l(D,V,D,p,B,M₁,I,D₁,V₁) ∧
      cond_order_sat_l(D₁,V₁,D₁) ∧ ccc_sat_l(w,D₁,V₁,D₁)⟫

theoremₛ samplingChain_in_model (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    SamplingChain_d pairs := by
  intro w P A S z b J H L G hw py alg hb ne high trials panel pos
  obtainₛ T,part := ⟪x ∈ A | ¬ x = z⟫
  obtain_dep ⟨R,res,labels⟩ := restrict_order Z (finitary Z alg) (fun x hx => ((part x).mp hx).1)
  have lab := label_trials Z trials panel pos part res
  have bt := (part b).mpr ⟨hb,ne⟩
  obtain_dep ⟨X,D,V,sys⟩ := build Z w P T R b
  have ord := Forest.order Z sys labels
  have ccc := forest_ccc Z hw py sys labels bt lab
  obtain_dep ⟨p,hp,top⟩ := Forest.top Z sys hw bt (fun d hd =>
    (res d b).mpr ⟨hd,bt,high d ((part d).mp hd).1⟩)
  obtain_dep ⟨K,W,o,fam,empty,read,big⟩ := ropen_completion_l zf ord
  have reg : Forest.Regular_d M D V K W o := ⟨fam,empty,read⟩
  obtain_dep ⟨B,M₁,t,I,D₁,V₁,_,_,_,_,_,_,_,_,names,pool,step,ord₁,_,_,_,cc,_⟩ :=
    RandomInput.sampling_in_model Z enum onto w P D V p K W o hw py ord hp top reg big
  refine ⟨T,R,X,D,V,K,W,o,p,B,M₁,t,I,D₁,V₁,part,res,labels,lab,sys,ord,ccc,reg,big,?_,
    hp,top,names,pool,step,ord₁,cc ccc⟩
  intro n hn
  obtainₛ U,pn := ⟪𝒫(n)⟫
  obtainₛ E,slots := ⟪n × U⟫ using pairs
  exact level_panel Z hw py hn pn slots sys labels bt reg big lab

def samplingChain : Sentence := ⟨samplingChain_m,samplingChain_m_freeClosed⟩

theoremₛ derives_samplingChain : Derives ZFC samplingChain := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact (samplingChain_sat_l I₀ z.1 (ZFC.models_zf_l z) η).mpr (samplingChain_in_model z enum onto)


end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
