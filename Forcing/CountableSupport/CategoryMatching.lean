import CategoryBranch
import CategoryOrder

/-! Bounded families and cofinal agreement give the covering lower bound. -/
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

set_predicate BoundedAt_d / boundedAt_m (w k) in M using I :=
  ⟪∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,k) →
    (∀ h ∈ A, Formula.satisfies_isFunctionFromTo_iff(h,w,w)) →
    ∃ g, Formula.satisfies_isFunctionFromTo_iff(g,w,w) ∧
      ∀ h ∈ A, Values.eventually_sat_l(w,h,g)⟫

set_predicate MatchesAt_d / matchesAt_m (w k) in M using I :=
  ⟪∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,k) →
    (∀ d ∈ A, Formula.satisfies_isFunctionFromTo_iff(d,w,w)) →
    ∃ q, Formula.satisfies_isFunctionFromTo_iff(q,w,w) ∧
      ∀ d ∈ A, Stem.matches_sat_l(w,q,d)⟫
end

theoremₛ predict (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (ord : M.IsOrdinal k) (matchAll : MatchesAt_d pairs w k)
    (code : Codes pairs w E) (lengths : M.IsSetFunctionFromTo pairs K w w)
    (size : M.CardinalLessOrEqual pairs A k)
    (family : ∀ h, M.mem h A → M.IsSetFunctionFromTo pairs h w w) :
    ∃ q, M.IsSetFunctionFromTo pairs q w w ∧ ∀ h, M.mem h A →
      ∃ d, CodeRun_d M E K h d ∧ Stem.Matches_d M w q d := by
  let ρ := ((Definable.nilEnv w).push E).push K
  let φ : BinarySchema 2 := {
    code := closedₛ WidthCoding.codeRun_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel h d : φ.denote ρ h d ↔ WidthCoding.CodeRun_d M E K h d :=
    readₛ WidthCoding.codeRun_sat_l M Z.1 ((ρ.push h).push d)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := N) (by
    intro h hh
    obtain_dep ⟨d,fd,enc⟩ := code_prefixes Z hw code lengths (family h hh)
    exact ⟨d,(space.2 d).mpr fd,(rel h d).mpr enc⟩)
  obtainₛ Q,ran := ⟪ranₛ(F)⟫
  obtain_dep ⟨q,fq,all⟩ := matchAll Q (small_range Z ord size fn.1 fn.2.1 ran) (by
    intro d hd
    obtain_dep ⟨h,hd'⟩ := (ran d).mp hd
    exact (space.2 d).mp (fn.output_mem_of_pairMember hd'))
  refine ⟨q,fq,fun h hh => ?_⟩
  obtain_dep ⟨d,hd⟩ := (fn.2.1 h).mp hh
  exact ⟨d,(rel h d).mp (law h d hd),all d ((ran d).mpr ⟨h,hd⟩)⟩

/-- Predict one finite part of every guide correctly at arbitrarily
late trials. At such a trial its move is used at the actual state. -/
theoremₛ meet_family (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (ord : M.IsOrdinal k) (bound : BoundedAt_d pairs w k) (matchAll : MatchesAt_d pairs w k)
    (size : M.CardinalLessOrEqual pairs H k) (dense : ∀ R, M.mem R H → DenseRows_d M w S R) :
    ∃ x, M.mem x N ∧ ∀ R, M.mem R H → Meets_d M w S R x := by
  obtain_dep ⟨J,plan⟩ := schedule Z hw space.1
  let ρ := ((Definable.nilEnv w).push S).push J
  let φ : BinarySchema 2 := {
    code := closedₛ guide_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel R h : φ.denote ρ R h ↔ Guide_d M S J R h :=
    readₛ guide_sat_l M Z.1 ((ρ.push R).push h)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨T,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := H) (Y := N) (by
    intro R hr
    obtain_dep ⟨h,hh,test⟩ := guide Z hw space plan (dense R hr)
    exact ⟨h,hh,(rel R h).mpr test⟩)
  obtainₛ A,ran := ⟪ranₛ(T)⟫
  have cap := small_range Z ord size fn.1 fn.2.1 ran
  have family h (ha : M.mem h A) : M.IsSetFunctionFromTo pairs h w w := by
    obtain_dep ⟨R,rh⟩ := (ran h).mp ha
    exact (space.2 h).mp (fn.output_mem_of_pairMember rh)
  obtain_dep ⟨g,fg,major⟩ := bound A cap family
  obtain_dep ⟨f,ff,deflt⟩ := fallback Z hw space plan
  obtain_dep ⟨K,env⟩ := envelope Z hw ff fg
  obtain_dep ⟨E,code⟩ := codes Z hw
  obtain_dep ⟨q,fq,all⟩ := predict Z hw space ord matchAll code env.fn cap family
  obtain_dep ⟨F,run⟩ := play Z hw code env ff deflt fq
  obtain_dep ⟨x,hx,extend⟩ := run_real Z hw space plan run
  refine ⟨x,hx,fun R hr i hi => ?_⟩
  obtain_dep ⟨h,rh⟩ := (fn.2.1 R).mp hr
  have ha := (ran h).mpr ⟨R,rh⟩
  obtain_dep ⟨d,enc,often⟩ := all h ha
  obtain_dep ⟨m,j,mj,visits⟩ := visit_on_match Z hw fg env run (family h ha)
    ((rel R h).mp (law R h rh)) (major h ha) enc often hi
  obtain_dep ⟨r,jr⟩ := (plan.1.2.1 j).mp (run.fn.output_mem_of_pairMember mj)
  obtain_dep ⟨t,ht,it,tr⟩ := visits r jr
  exact ⟨t,ht,it,fun v hv => extend m j r mj jr v (tr v hv)⟩

theoremₛ below_cov (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (ord : M.IsOrdinal k) (bound : BoundedAt_d pairs w k) (matchAll : MatchesAt_d pairs w k) :
    (membership M w S N).Below pairs k := by
  intro A size all
  obtainₛ W,prod := ⟪w × S⟫ using pairs
  obtain_dep ⟨H,cap,dense,chosen⟩ := code_family Z prod ord size (fun X hx => (all X hx).2)
  obtain_dep ⟨x,hx,meets⟩ := meet_family Z hw space ord bound matchAll cap
    (fun R hr => (dense R hr).2)
  refine ⟨x,hx,fun X hx bad => ?_⟩
  obtain_dep ⟨R,hr,_,miss⟩ := chosen X hx
  exact miss x bad (meets R hr)

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
