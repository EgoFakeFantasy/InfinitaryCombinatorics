import Formalizations.UniversalNull.ChartLaw
import Formalizations.UniversalNull.BorelIsomorphism

/-! Full quantification over the model's atomless Borel probabilities, with Borel zero supersets for arbitrary sets. The coin probability is constructed in the same model. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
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
variable (hw : M.IsOmega w) (py : pow P w)
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh
local_alias "val" => UnitReal_d pairs w
local_alias "bor" => Borel_d pairs w P

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate OuterZero_d / outerZero_m (w P X) in M using I₀ :=
  ⟪X ⊆ P ∧ ∀ ν, Laws.law_sat_l(w,P,ν) → ∃ Y, X ⊆ Y ∧ Laws.negligible_sat_l(ν,Y)⟫

set_predicate Representation_d / representation_m (w P μ) in M using I₀ :=
  ⟪Laws.haar_sat_l(w,P,μ) ∧
    (∀ ν, Laws.law_sat_l(w,P,ν) → ∃ D E f g,
      chart_sat_l(w,P,D,f) ∧ Laws.isomorphism_sat_l(w,P,μ,ν,D,E,f,g)) ∧
    (∀ D f, chart_sat_l(w,P,D,f) → ∃ ν, Laws.law_sat_l(w,P,ν) ∧ Laws.push_sat_l(w,P,D,f,μ,ν)) ∧
    ∀ X, universal_sat_l(w,P,X) ↔ OuterZero_d(w,P,X)⟫

set_predicate AllProbabilities_d / allProbabilities_m () bound in M using I₀ :=
  ⟪∀ w P, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    ∃ μ, Representation_d(w,P,μ)⟫
end

variable (coin : Haar_d pairs w P μ)

include hw coin in
theoremₛ push_chart (ch : Chart_d pairs w P D f) :
    ∃ ν, Law_d pairs w P ν ∧ Push_d pairs w P D f μ ν := by
  obtain ⟨ν,tab⟩ := image_table Z coin.1 D f
  obtainₛ U,comp := ⟪x ∈ P | x ∉ D⟫
  have d : Conull_d M P μ D := by
    obtain ⟨N,n,sub⟩ := ch.2.1
    refine ⟨U,(coin.2.1 _ (borel_comp Z ch.1 comp)).mpr
      (null_sub Z n (fun x h => sub _ ((comp x).mp h).1 ((comp x).mp h).2)),?_⟩
    intro x
    rw [comp x]
    exact ⟨fun h => ⟨ch.1.1 x h,fun g => g.2 h⟩,
      fun h => Classical.byContradiction fun n => h.2 ⟨h.1,n⟩⟩
  have mb := chart_law Z hw coin.1 ch tab d
  refine ⟨ν,mb,ch.2.2.1.1,?_⟩
  intro X bx
  obtain ⟨r,xr⟩ := mb.1 _ bx
  obtain ⟨_,Y,pre,yr⟩ := (tab _ _).mp xr
  have le := reflexive Z hw (price Z mb xr)
  exact ⟨Y,r,r,pre,yr,xr,le,le⟩

include hw py coin in
theoremₛ represent (nu : Law_d pairs w P ν) :
    ∃ D E f g, Chart_d pairs w P D f ∧ Isomorphism_d pairs w P μ ν D E f g := by
  obtain ⟨D,E,f,g,iso⟩ := isomorphic Z hw py coin.1 nu
  exact ⟨D,E,f,g,chart Z coin.1 nu iso
    (fun _ sm => (coin.2.1 _ (small_borel Z coin.1 sm)).mp sm),iso⟩

include hw py coin in
theoremₛ outer_iff (X : M.Domain) : Universal_d pairs w P X ↔ OuterZero_d pairs w P X := by
  rw [hull_law Z w P hw py X]
  constructor
  · rintro ⟨sub,all⟩
    refine ⟨sub,?_⟩
    intro ν nu
    obtain ⟨D,E,f,g,ch,_,_,pf,_⟩ := represent Z hw py coin nu
    obtain ⟨B,T,xb,bb,pre,null⟩ := all D f ch
    obtain ⟨s,ts,zero⟩ := (coin.2.1 T (ch.2.2.2.1 _ _ bb pre)).mpr null
    obtain ⟨r,br⟩ := nu.1 _ bb
    have e := matched_price Z coin.1 nu (pf.2 _ bb) pre ts br
    exact ⟨B,xb,r,br,fun pos => zero (le_positive Z hw (price Z nu br) (price Z coin.1 ts) e.2 pos)⟩
  rintro ⟨sub,all⟩
  refine ⟨sub,?_⟩
  intro D f ch
  obtain ⟨ν,nu,pf⟩ := push_chart Z hw coin ch
  obtain ⟨B,xb,r,br,zero⟩ := all ν nu
  have bb := borel Z nu br
  obtain ⟨Y,s,t,pre,ys,bt,eq⟩ := pf.2 _ bb
  have e := unique Z nu bt br
  subst t
  exact ⟨B,Y,xb,bb,pre,(coin.2.1 _ (borel Z coin.1 ys)).mp
    ⟨s,ys,fun pos => zero (le_positive Z hw (price Z coin.1 ys) (price Z nu br) eq.1 pos)⟩⟩

theoremₛ all_probabilities : AllProbabilities_d pairs := by
  intro w P hw py
  obtain ⟨μ,coin⟩ := haar Z hw py
  exact ⟨μ,coin,fun _ => represent Z hw py coin,fun _ _ => push_chart Z hw coin,outer_iff Z hw py coin⟩

def allProbabilities : Sentence := ⟨allProbabilities_m,allProbabilities_m_freeClosed⟩

theoremₛ derives_allProbabilities : Derives ZFC allProbabilities := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  intro η
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact (allProbabilities_sat_l I₀ z.1 ⟨Fin.elim0,η⟩).mpr (all_probabilities z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
