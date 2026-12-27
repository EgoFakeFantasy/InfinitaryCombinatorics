import Formalizations.MeetingMADNegativeInner.NativeGenericMapBundle
import MassPieces
import CantorCost

/-! Actual reciprocal finite-weight sums, encoded without external
rational numbers. For a finite denominator D, a row section T at x
has size at most |D| / |weight(x)| exactly when T×weight(x) injects
into D. Uniform finite normalized bounds are the summable condition.
All rows, denominator sets, and inequalities are model objects. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (M : Structure.{u}) in
set_predicate ReciprocalSection_d / reciprocalSection_m (Q x T) in M :=
  ⟪∀ t, t ∈ T ↔ entry_sat_l(x,t,Q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ReciprocalTest_d / reciprocalTest_m (w Y f D Q) in M using I :=
  ⟪finite_sat_l(w,Y) ∧ finite_sat_l(w,D) ∧ finite_sat_l(w,Q) ∧
    (∀ q ∈ Q, ∃ x ∈ Y, ∃ t, kpair_sat_l(q,x,t)) ∧
    ∀ x ∈ Y, ∃ T C R, reciprocalSection_sat_l(Q,x,T) ∧ entry_sat_l(x,C,f) ∧
      Formula.satisfies_isCartesianProduct_iff(R,T,C) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(R,D)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ReciprocalSmall_d / reciprocalSmall_m (w X f) in M using I :=
  ⟪∃ m ∈ w, ∀ Y D Q, Y ⊆ X → reciprocalTest_sat_l(w,Y,f,D,Q) →
      ∃ R, Formula.satisfies_isCartesianProduct_iff(R,m,D) ∧
        Formula.satisfies_cardinalLessOrEqual_iff(Q,R)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate HarmonicWeight_d / harmonicWeight_m (w f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,w,w) ∧
    ∀ x d, entry_sat_l(x,d,f) → Formula.satisfies_isSuccessor_iff(d,x)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate HarmonicSmall_d / harmonicSmall_m (w X) in M using I :=
  ⟪X ⊆ w ∧ ∃ f, harmonicWeight_sat_l(w,f) ∧ reciprocalSmall_sat_l(w,X,f)⟫

/-- The actual harmonic weights are the successor finite ordinals.
The reciprocal test definition uses exactly the integer inequality
(copies of 1/(x+1)) <= a common denominator, not an approximation
to the ideal by row widths. -/
theoremₛ harmonic_weight_exists {w : M.Domain} (hw : M.IsOmega w) :
    ∃ f, HarmonicWeight_d pairs w f := by
  obtainₛ f,fn,law := ⟪x ∈ w ↦ d ∈ w | Formula.satisfies_isSuccessor_iff(d,x)⟫ using pairs
  case total =>
    intro x xw
    obtain_dep ⟨d,su,_⟩ := hw.1.2 x xw
    exact ⟨d,su⟩
  case unique => exact fun _ _ _ _ a b => a.eq Z.1 b
  case bound =>
    intro x d xw su
    obtain_dep ⟨e,es,ew⟩ := hw.1.2 x xw
    exact su.eq Z.1 es ▸ ew
  exact ⟨f,fn,fun x d h => ((law x d).mp h).2⟩

/-- Weight comparison: larger denominators give weaker smallness. -/
theoremₛ reciprocal_small_mono {w X f g : M.Domain}
    (small : ReciprocalSmall_d pairs w X f)
    (weights : ∀ x C D, M.mem x X → Entry_d M x C f → Entry_d M x D g →
      M.CardinalLessOrEqual pairs C D)
    (ff : ∀ x, M.mem x X → ∃ C, Entry_d M x C f) :
    ReciprocalSmall_d pairs w X g := by
  obtain_dep ⟨m,mw,bound⟩ := small
  refine ⟨m,mw,fun Y D Q YX test => bound Y D Q YX ?_⟩
  refine ⟨test.1,test.2.1,test.2.2.1,test.2.2.2.1,?_⟩
  intro x xY
  obtain_dep ⟨T,C,R,sec,xc,prod,le⟩ := test.2.2.2.2 x xY
  obtain_dep ⟨C',xc'⟩ := ff x (YX x xY)
  obtain_dep ⟨R',prod'⟩ := ZF.exists_cartesianProduct zf pairs T C'
  exact ⟨T,C',R',sec,xc',prod',CantorMass.trans Z
    (CantorMass.product Z prod' prod (CantorMass.refl Z T) (weights x C' C (YX x xY) xc' xc)) le⟩

/-- Multiplication of a denominator by one fixed finite constant
does not change the reciprocal summability ideal. The proof uses
literal finite cardinal-product comparisons; no external arithmetic
or Archimedean assumption on the model's omega is involved. -/
theoremₛ reciprocal_small_scaled {w X f g L : M.Domain}
    (hw : M.IsOmega w) (finL : Finite_d pairs w L)
    (small : ReciprocalSmall_d pairs w X g)
    (weights : ∀ x C D, M.mem x X → Entry_d M x C f → Entry_d M x D g →
      ∃ R, M.IsCartesianProduct pairs R L C ∧ M.CardinalLessOrEqual pairs D R)
    (gf : ∀ x, M.mem x X → ∃ D, Entry_d M x D g) :
    ReciprocalSmall_d pairs w X f := by
  obtain_dep ⟨m,mw,bound⟩ := small
  have fm : Finite_d pairs w m := ⟨m,mw,CantorMass.refl Z m⟩
  obtain_dep ⟨J,jprod⟩ := ZF.exists_cartesianProduct zf pairs m L
  obtain_dep ⟨k,kw,eq⟩ := CantorMass.finite_size Z hw (ZF.finite_product_l pairs zf hw fm finL jprod)
  obtain_dep ⟨e,eb⟩ := eq.symm zf pairs
  refine ⟨k,kw,?_⟩
  intro Y D Q YX test
  obtain_dep ⟨D',dprod⟩ := ZF.exists_cartesianProduct zf pairs L D
  have finD' := ZF.finite_product_l pairs zf hw finL test.2.1 dprod
  have test' : ReciprocalTest_d pairs w Y g D' Q := by
    refine ⟨test.1,finD',test.2.2.1,test.2.2.2.1,?_⟩
    intro x xY
    obtain_dep ⟨T,C,R,sec,xc,rprod,le⟩ := test.2.2.2.2 x xY
    obtain_dep ⟨C',xc'⟩ := gf x (YX x xY)
    obtain_dep ⟨W',wprod,c'W⟩ := weights x C C' (YX x xY) xc xc'
    obtain_dep ⟨R',r'prod⟩ := ZF.exists_cartesianProduct zf pairs T C'
    obtain_dep ⟨U,uProd⟩ := ZF.exists_cartesianProduct zf pairs T W'
    obtain_dep ⟨I,iProd⟩ := ZF.exists_cartesianProduct zf pairs T L
    obtain_dep ⟨V,vProd⟩ := ZF.exists_cartesianProduct zf pairs I C
    obtain_dep ⟨I',i'Prod⟩ := ZF.exists_cartesianProduct zf pairs L T
    obtain_dep ⟨V',v'Prod⟩ := ZF.exists_cartesianProduct zf pairs I' C
    obtain_dep ⟨P,pProd⟩ := ZF.exists_cartesianProduct zf pairs L R
    have r'U := CantorMass.product Z r'prod uProd (CantorMass.refl Z T) c'W
    have UV := CantorMass.unassoc Z iProd vProd wprod uProd
    have VV := CantorMass.product Z vProd v'Prod (CantorMass.swap Z iProd i'Prod) (CantorMass.refl Z C)
    have VP := CantorMass.assoc Z i'Prod v'Prod rprod pProd
    have PD := CantorMass.product Z pProd dprod (CantorMass.refl Z L) le
    exact ⟨T,C',R',sec,xc',r'prod,CantorMass.trans Z r'U
      (CantorMass.trans Z UV (CantorMass.trans Z VV (CantorMass.trans Z VP PD)))⟩
  obtain_dep ⟨R,rprod,le⟩ := bound Y D' Q YX test'
  obtain_dep ⟨R',r'prod⟩ := ZF.exists_cartesianProduct zf pairs J D
  obtain_dep ⟨H,hprod⟩ := ZF.exists_cartesianProduct zf pairs k D
  exact ⟨H,hprod,CantorMass.trans Z le (CantorMass.trans Z
    (CantorMass.unassoc Z jprod r'prod dprod rprod)
    (CantorMass.product Z r'prod hprod ⟨e,eb.1⟩ (CantorMass.refl Z D)))⟩

#print axioms harmonic_weight_exists
#print axioms reciprocal_small_mono
#print axioms reciprocal_small_scaled
end Formalizations.MeetingMADNegativeInner
