import Formalizations.MeetingMADNegativeInner.PairCodeClub
import SmallBasis
import YesMetaZFC.SetTheory.FunctionRetraction

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal InfinitaryCombinatorics.CountableSupport
open scoped YesMetaZFC.Tactic.Slim

namespace Formalizations.MeetingMADNegativeInner

noncomputable section

universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DenseEnum_d / denseEnum_m (w B R f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,w,B) ∧
    ∀ p ∈ B, ∃ i ∈ w, ∃ q, Formula.satisfies_orderedPairMem_iff(i,q,f) ∧
      below_sat_l(B,R,B,q,p)⟫

variable (I : kpair_convention_l.Interpretation M) (K : M.Models KP) in
set_predicate CanonDense_d / canonDense_m (w B R f) in M using I, K :=
  ⟪DenseEnum_d(w,B,R,f) ∧ ∀ g, DenseEnum_d(w,B,R,g) →
    Formula.satisfies_extensionalEq_iff_eq(f,g) ∨ js_less_formula_l(f,g)⟫

variable (C : M.Models ZFC) (vl : M.SatisfiesSentence Axioms.vl_axiom)
local notation "Z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- Any known dense basis of size at most w has an actual total w-indexed
dense enumeration, with possible repeats and no external choice of names. -/
theorem denseEnum_of_basis {w B R : M.Domain}
    (inhabited : ∃ p, M.mem p B) (basis : HasBasis_d I B R w) :
    ∃ f, DenseEnum_d I w B R f := by
  obtain ⟨D,sub,⟨g,hg⟩,dense⟩ := basis
  obtain ⟨p,hp⟩ := inhabited
  obtain ⟨q,_,hq⟩ := dense p hp
  obtain ⟨f,fn,back⟩ := ZF.injection_retract_l I Z hg (fun _ hx => hx) hq
  have fn' : M.IsSetFunctionFromTo I f w B := ⟨fn.1,fn.2.1,
    fun i hi => (fn.2.2 i hi).imp (fun x hx => ⟨sub x hx.1,hx.2⟩)⟩
  refine ⟨f,fn',fun p hp => ?_⟩
  obtain ⟨q,hq,hD⟩ := dense p hp
  obtain ⟨i,hi,qi⟩ := hg.1.2.2 q hD
  exact ⟨i,hi,q,back q i qi,hq⟩

include vl in
/-- In actual V=L every existing dense enumeration has a unique least one.
The least choice is a fixed pure object-language formula. The proof takes
a bounded predecessor segment of one witness and does not assume a class
choice function or external well-foundedness. -/
theorem canonDense_exists {w B R : M.Domain}
    (hExists : ∃ f, DenseEnum_d I w B R f) :
    ∃ f, CanonDense_d I w B R f := by
  obtain ⟨f,hf⟩ := hExists
  let KP₁ := ZF.models_kpi_l Z
  have all : ∀ x : M.Domain, L_d x := (vl_sat_l K (fun _ => w)).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl (fun _ => w))
  obtain ⟨A,_,initial⟩ := js_initial_exists_l KP₁ (all f)
  let φ : UnarySchema 3 := {code := closedₛ denseEnum_m (.bound 3) (.bound 2) (.bound 1) .newest}
  let η : Env M 3 := ⟨fun i => [R,B,w].get i,fun _ => w⟩
  have read x : φ.denote η x ↔ DenseEnum_d I w B R x := by
    simp only [φ,schema_read,denseEnum_sat_l I Z.1]
    rfl
  obtain ⟨D,hd⟩ := ZF.separation_exists_d Z φ η A
  by_cases ex : ∃ x, M.mem x D
  · obtain ⟨d,hm,min⟩ := js_min_l KP₁ (fun x _ => all x) ex
    have ⟨da,good⟩ := (hd d).mp hm
    have df := (initial.2 d).mp da
    refine ⟨d,(read d).mp good,fun g hg => ?_⟩
    rcases js_compare_l KP₁ (all f) (all g) with e | fg | gf
    · exact Or.inr (e ▸ df)
    · exact Or.inr (js_trans_l KP₁ df fg)
    · exact min g ((hd g).mpr ⟨(initial.2 g).mpr gf,(read g).mpr hg⟩)
  · refine ⟨f,hf,fun g hg => ?_⟩
    rcases js_compare_l KP₁ (all f) (all g) with e | fg | gf
    · exact Or.inl e
    · exact Or.inr fg
    · exact (ex ⟨g,(hd g).mpr ⟨(initial.2 g).mpr gf,(read g).mpr hg⟩⟩).elim

theorem canonDense_unique {w B R f g : M.Domain}
    (hf : CanonDense_d I w B R f) (hg : CanonDense_d I w B R g) : f = g := by
  let KP₁ := ZF.models_kpi_l Z
  rcases hf.2 g hg.1 with e | fg
  · exact e
  rcases hg.2 f hf.1 with e | gf
  · exact e.symm
  · exact (js_irrefl_l KP₁ f (js_trans_l KP₁ fg gf)).elim

include vl in
theorem canonDense_of_basis {w B R : M.Domain}
    (inhabited : ∃ p, M.mem p B) (basis : HasBasis_d I B R w) :
    ∃ f, CanonDense_d I w B R f :=
  canonDense_exists C vl (denseEnum_of_basis C inhabited basis)

#print axioms canonDense_of_basis
#print axioms canonDense_unique

end

end Formalizations.MeetingMADNegativeInner



