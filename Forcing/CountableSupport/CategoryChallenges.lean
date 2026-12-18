import CategoryTimed

/-! Two successive matching tests suffice to avoid an arbitrary meager set. -/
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
variable (I : kpair_convention_l.Interpretation M)

set_predicate FirstTest_d / firstTest_m (w S J R H) in M using I :=
  ⟪∃ h, Formula.satisfies_isFunctionFromTo_iff(h,w,w) ∧ guide_sat_l(S,J,R,h) ∧
    horizons_sat_l(w,h,H)⟫

set_predicate SecondTest_d / secondTest_m (w S J E K R l) in M using I :=
  ⟪∃ h A d, Formula.satisfies_isFunctionFromTo_iff(h,w,w) ∧ guide_sat_l(S,J,R,h) ∧
    trials_sat_l(w,K,h,A) ∧ WidthCoding.codeRun_sat_l(E,K,h,d) ∧ offers_sat_l(w,E,A,d,l)⟫

set_predicate Solves_d / solves_m (w S J E K q x) in M using I :=
  ⟪∀ R l, SecondTest_d(w,S,J,E,K,R,l) → Stem.matches_sat_l(w,q,l) → meets_sat_l(w,S,R,x)⟫
end

theoremₛ first_test (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (plan : Schedule pairs w S J) (dense : DenseRows_d M w S R) :
    ∃ H, M.mem H N ∧ FirstTest_d pairs w S J R H := by
  obtain_dep ⟨h,hh,steps⟩ := guide Z hw space plan dense
  have fh := (space.2 h).mp hh
  obtain_dep ⟨H,fn,bounds⟩ := horizons Z hw fh
  exact ⟨H,(space.2 H).mpr fn,h,fh,steps,bounds⟩

theoremₛ second_test (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (code : Codes pairs w E) (env : Envelope pairs w f g K)
    (ff : M.IsSetFunctionFromTo pairs f w w)
    (defaultMove : ∀ k j, Entry_d M k j f → Move_d M J k j)
    (first : FirstTest_d pairs w S J R H) (hits : Stem.Matches_d M w g H) :
    ∃ l, M.mem l N ∧ SecondTest_d pairs w S J E K R l := by
  obtain_dep ⟨h,fh,steps,bounds⟩ := first
  obtain_dep ⟨A,inf,trials⟩ := good_trials Z hw env ff
    (fun k j kj => (defaultMove k j kj).1) bounds hits
  obtain_dep ⟨d,fd,enc⟩ := code_prefixes Z hw code env.fn fh
  obtain_dep ⟨l,fl,ok⟩ := offers Z hw code inf fd
  exact ⟨l,(space.2 l).mpr fl,h,A,d,fh,steps,trials,enc,ok⟩

/-- The real depends only on the envelope and predictor. The same
union works for every test passed by the predictor. -/
theoremₛ solve_tests (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (plan : Schedule pairs w S J) (code : Codes pairs w E)
    (env : Envelope pairs w f g K) (ff : M.IsSetFunctionFromTo pairs f w w)
    (defaultMove : ∀ k j, Entry_d M k j f → Move_d M J k j)
    (fq : M.IsSetFunctionFromTo pairs q w w) :
    ∃ x, M.mem x N ∧ Solves_d pairs w S J E K q x := by
  obtain_dep ⟨p,fp,dec⟩ := partial_matcher Z hw fq E
  obtain_dep ⟨F,run⟩ := timed_play Z hw code env ff defaultMove fp
  obtain_dep ⟨x,hx,extend⟩ := motion_real Z hw space plan run.fn
    (fun n k nk => (run.inside n k nk).1) run.move
  refine ⟨x,hx,?_⟩
  rintro R l ⟨h,A,d,fh,steps,trials,enc,off⟩ hit
  exact timed_visit Z plan env run extend fh steps trials enc (dec A d l off hit)

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
