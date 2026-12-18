import CategoryEstimates

/-! Make the bounds uniform in the dominating family before selecting a predictor. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}
open WidthCoding

section
variable (M : Structure.{u})

set_predicate Budget_d / budget_m (f g K) in M :=
  ⟪(∀ o, Formula.satisfies_isEmpty_iff(o) → ∀ x, entry_sat_l(o,x,K) → o ∈ x) ∧
    ∀ n m x y, Formula.satisfies_isSuccessor_iff(m,n) →
      entry_sat_l(n,x,K) → entry_sat_l(m,y,K) → grow_sat_l(f,g,n,x,y)⟫
end

/-- Select the envelope before the predictor. A guide will be encoded
at the lengths associated with its chosen eventual bound. -/
theoremₛ select_envelopes (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (ff : M.IsSetFunctionFromTo pairs f w w)
    (all : ∀ g, M.mem g D → M.IsSetFunctionFromTo pairs g w w) :
    ∃ T, M.IsSetFunctionFromTo pairs T D N ∧ ∀ g K, Entry_d M g K T → Envelope pairs w f g K := by
  let ρ := (Definable.nilEnv w).push f
  let φ : BinarySchema 1 := {
    code := closedₛ budget_m (.bound 2) (.bound 1) .newest }
  have rel g K : φ.denote ρ g K ↔ Budget_d M f g K :=
    readₛ budget_sat_l M Z.1 ((ρ.push g).push K)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨T,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := D) (Y := N) (by
    intro g hg
    obtain_dep ⟨K,env⟩ := envelope Z hw ff (all g hg)
    exact ⟨K,(space.2 K).mpr env.fn,(rel g K).mpr ⟨env.init,env.step⟩⟩)
  refine ⟨T,fn,fun g K gK => ?_⟩
  obtain ⟨init,step⟩ := (rel g K).mp (law g K gK)
  exact ⟨(space.2 K).mp (fn.output_mem_of_pairMember gK),init,step⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Success_d / success_m (w S J E T v x) in M using I :=
  ⟪∀ g q K, kpair_sat_l(v,g,q) → entry_sat_l(g,K,T) →
    ∀ R h d, Formula.satisfies_isFunctionFromTo_iff(h,w,w) →
      guide_sat_l(S,J,R,h) → Values.eventually_sat_l(w,h,g) →
      WidthCoding.codeRun_sat_l(E,K,h,d) → Stem.matches_sat_l(w,q,d) → meets_sat_l(w,S,R,x)⟫

theoremₛ real_from_pair (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (plan : Schedule pairs w S J) (code : Codes pairs w E)
    (ff : M.IsSetFunctionFromTo pairs f w w)
    (defaultMove : ∀ k j, Entry_d M k j f → Move_d M J k j)
    (fn : M.IsSetFunctionFromTo pairs T D N)
    (law : ∀ g K, Entry_d M g K T → Envelope pairs w f g K)
    (hg : M.mem g D) (fg : M.IsSetFunctionFromTo pairs g w w)
    (fq : M.IsSetFunctionFromTo pairs q w w) (pair : KPair_d M v g q) :
    ∃ x, M.mem x N ∧ Success_d pairs w S J E T v x := by
  obtain_dep ⟨K,gK⟩ := (fn.2.1 g).mp hg
  have env := law g K gK
  obtain_dep ⟨F,run⟩ := play Z hw code env ff defaultMove fq
  obtain_dep ⟨x,hx,extend⟩ := run_real Z hw space plan run
  refine ⟨x,hx,?_⟩
  intro b y L by' bL R h d fh steps le enc often
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M by' pair
  have eq := fn.1.2 _ K L gK bL
  subst L
  intro i hi
  obtain_dep ⟨m,j,mj,visits⟩ := visit_on_match Z hw fg env run fh steps le enc often hi
  obtain_dep ⟨r,jr⟩ := (plan.1.2.1 j).mp (run.fn.output_mem_of_pairMember mj)
  obtain_dep ⟨t,ht,it,tr⟩ := visits r jr
  exact ⟨t,ht,it,fun v hv => extend m j r mj jr v (tr v hv)⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
