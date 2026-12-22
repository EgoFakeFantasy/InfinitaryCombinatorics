import Formalizations.UniversalNull.ForestSamplingChain
import Formalizations.UniversalNull.SampleCountable

/-! A single strictly positive probability on the forest completion.
For each positive open set a condition in it determines a witnessing
format. The label hypothesis consists of trials of directed sets. -/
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

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate ForestProbability_d / forestProbability_m () bound in M using K₀ :=
  ⟪∀ w P X T R b D V A S z J H L G,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    system_sat_l(w,P,X,T,R,b,D,V) → cond_order_sat_l(T,R,T) → b ∈ T →
    regular_sat_l(D,V,A,S,z) → BooleanZF.cba_sat_l(A,S,z) →
    labelTrials_sat_l(w,T,R,J,H,L,G) →
    ccc_sat_l(w,D,V,D) ∧ ∃ N I O F Y f, trials_sat_l(w,N,I,O) ∧
      panel_sat_l(A,S,z,N,F) ∧ Samples.positive_sat_l(w,A,z,O,F) ∧
      FilterZF.maximal_sat_d(I,Y) ∧ O ⊆ Y ∧ probability_sat_l(w,A,S,z,f) ∧
      ∀ x r, entry_sat_l(x,r,f) → limit_sat_l(w,Y,F,x,r)⟫

theoremₛ forestProbability_in_model : ForestProbability_d pairs := by
  intro w P X T R b D V A S z J H L G hw py sys labels hb reg alg lab
  obtainₛ B,un := ⟪w ∪ A⟫
  obtainₛ C,rel,read := ⟪n,x ∈ B | ∃ p ∈ x, level_sat_l(w,P,b,p,n)⟫ using pairs
  refine ⟨forest_ccc Z hw py sys labels hb lab,
    countableBlend_in_model Z w A S z C hw (finitary Z alg) ?_ ?_⟩
  · intro n hn
    obtainₛ U,pn := ⟪𝒫(n)⟫
    obtainₛ I,slots := ⟪n × U⟫ using pairs
    obtain_dep ⟨N,Q,O,F,tr,panel,freq⟩ :=
      level_panel Z hw py hn pn slots sys labels hb reg alg lab
    refine ⟨N,Q,O,F,tr,panel,?_⟩
    intro x hx nx
    obtain_dep ⟨_,_,p,px,lp⟩ := (read n x).mp nx
    exact freq x hx p px lp
  intro x hx ne
  obtain_dep ⟨p,px⟩ := Insertion.nonempty_open Z reg ne
  obtain_dep ⟨_,n,hn,lp⟩ := (sys.2.1 p).mp ((((reg.1 x).mp hx).1 p px).1)
  exact ⟨n,hn,(read n x).mpr ⟨(un n).mpr (.inl hn),(un x).mpr (.inr hx),p,px,lp⟩⟩

def forestProbability : Sentence := ⟨forestProbability_m,forestProbability_m_freeClosed⟩

theoremₛ derives_forestProbability : Derives ZFC forestProbability := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (forestProbability_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (forestProbability_in_model z)


end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
