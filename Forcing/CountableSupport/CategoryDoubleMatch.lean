import CategoryChallenges

/-! Recover the covering lower bound by two applications of the matching principle. -/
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

/-- Uniformize one test per code, then match the entire internal
range. This step is applied twice, with the same size parameter. -/
theoremₛ match_tests (space : Space_d pairs w S N) (ord : M.IsOrdinal k)
    (matchAll : MatchesAt_d pairs w k) (size : M.CardinalLessOrEqual pairs D k)
    {l} (φ : BinarySchema l) (ρ : Env M l) {P : M.Domain → M.Domain → Prop}
    (rel : ∀ R H, φ.denote ρ R H ↔ P R H)
    (total : ∀ R, M.mem R D → ∃ H, M.mem H N ∧ P R H) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ ∀ R, M.mem R D →
      ∃ H, P R H ∧ Stem.Matches_d M w g H := by
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := D) (Y := N) (by
    intro R hr
    obtain_dep ⟨H,hh,ok⟩ := total R hr
    exact ⟨H,hh,(rel R H).mpr ok⟩)
  obtainₛ A,ran := ⟪ranₛ(F)⟫
  obtain_dep ⟨g,fg,hit⟩ := matchAll A (small_range Z ord size fn.1 fn.2.1 ran) (by
    intro H hh
    obtain_dep ⟨R,rh⟩ := (ran H).mp hh
    exact (space.2 H).mp (fn.output_mem_of_pairMember rh))
  refine ⟨g,fg,fun R hr => ?_⟩
  obtain_dep ⟨H,rh⟩ := (fn.2.1 R).mp hr
  exact ⟨H,(rel R H).mp (law R H rh),hit H ((ran H).mpr ⟨R,rh⟩)⟩

theoremₛ meet_by_matches (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (ord : M.IsOrdinal k) (matchAll : MatchesAt_d pairs w k)
    (size : M.CardinalLessOrEqual pairs D k) (dense : ∀ R, M.mem R D → DenseRows_d M w S R) :
    ∃ x, M.mem x N ∧ ∀ R, M.mem R D → Meets_d M w S R x := by
  obtain_dep ⟨J,plan⟩ := schedule Z hw space.1
  let ρ := (((Definable.nilEnv w).push w).push S).push J
  let φ : BinarySchema 3 := {
    code := closedₛ firstTest_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel R H : φ.denote ρ R H ↔ FirstTest_d pairs w S J R H :=
    readₛ firstTest_sat_l pairs Z.1 ((ρ.push R).push H)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,first⟩ := match_tests Z space ord matchAll size φ ρ rel
    (fun R hr => first_test Z hw space plan (dense R hr))
  obtain_dep ⟨f,ff,defaultMove⟩ := fallback Z hw space plan
  obtain_dep ⟨K,env⟩ := envelope Z hw ff fg
  obtain_dep ⟨E,code⟩ := codes Z hw
  let ρ := (((((Definable.nilEnv w).push w).push S).push J).push E).push K
  let φ : BinarySchema 5 := {
    code := closedₛ secondTest_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel R l : φ.denote ρ R l ↔ SecondTest_d pairs w S J E K R l :=
    readₛ secondTest_sat_l pairs Z.1 ((ρ.push R).push l)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨q,fq,second⟩ := match_tests Z space ord matchAll size φ ρ rel (by
    intro R hr
    obtain_dep ⟨H,test,hits⟩ := first R hr
    exact second_test Z hw space code env ff defaultMove test hits)
  obtain_dep ⟨x,hx,solve⟩ := solve_tests Z hw space plan code env ff defaultMove fq
  refine ⟨x,hx,fun R hr => ?_⟩
  obtain_dep ⟨l,test,hits⟩ := second R hr
  exact solve R l test hits

/-- Covering lower bound without a boundedness assumption on families. -/
theoremₛ below_cov_of_matches (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (ord : M.IsOrdinal k) (matchAll : MatchesAt_d pairs w k) :
    (membership M w S N).Below pairs k := by
  intro A size all
  obtainₛ W,prod := ⟪w × S⟫ using pairs
  obtain_dep ⟨D,cap,dense,chosen⟩ := code_family Z prod ord size (fun X hx => (all X hx).2)
  obtain_dep ⟨x,hx,meets⟩ := meet_by_matches Z hw space ord matchAll cap
    (fun R hr => (dense R hr).2)
  refine ⟨x,hx,fun X hx bad => ?_⟩
  obtain_dep ⟨R,hr,_,miss⟩ := chosen X hx
  exact miss x bad (meets R hr)

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
