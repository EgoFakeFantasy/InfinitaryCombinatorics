import Formalizations.MeetingMADNegativeInner.DyadicProperIdeal
import CantorNull

/-! The literal finite binary prefix interpretation of the fixed dyadic
grid. The same actual book of level bijections is used for every set. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TraceDecodeBook_d / traceDecodeBook_m (w K J) in M using I :=
  ⟪∀ i ∈ w, ∃ g, entry_sat_l(i,g,J) ∧ dyadicPowerDecode_sat_l(K,i,g) ∧
    ∀ h, entry_sat_l(i,h,J) → Formula.satisfies_extensionalEq_iff_eq(h,g)⟫

variable (M : Structure.{u}) in
set_predicate TraceHit_d / traceHit_m (J X i x) in M :=
  ⟪∃ t g a p, t ⊆ i ∧ CantorMass.agree_sat_l(i,t,x) ∧ entry_sat_l(i,g,J) ∧
    entry_sat_l(t,a,g) ∧ kpair_sat_l(p,i,a) ∧ p ∈ X⟫

variable (M : Structure.{u}) in
set_predicate TraceLateHit_d / traceLateHit_m (w J X a x) in M :=
  ⟪∃ i ∈ w, i ∉ a ∧ traceHit_sat_l(J,X,i,x)⟫

variable (M : Structure.{u}) in
set_predicate TraceInfHit_d / traceInfHit_m (w J X x) in M :=
  ⟪∀ a ∈ w, traceLateHit_sat_l(w,J,X,a,x)⟫

variable (M : Structure.{u}) in
set_predicate TraceEarlyTest_d / traceEarlyTest_m (J X a i y) in M :=
  ⟪i ∉ a ∧ traceHit_sat_l(J,X,i,y)⟫
variable (I : kpair_convention_l.Interpretation M) in
set_predicate DyadicTraceNull_d / dyadicTraceNull_m (w P J X) in M using I :=
  ⟪∃ B, (∀ x, x ∈ B ↔ x ∈ P ∧ traceInfHit_sat_l(w,J,X,x)) ∧
    CantorMass.null_sat_l(w,P,B)⟫

variable {w K W P J X i a x y : M.Domain}

theorem trace_decode_book (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W) :
    ∃ J, TraceDecodeBook_d pairs w K J :=
  dyadic_power_decode_book Z hw grid

theorem trace_hit_congr (hit : TraceHit_d M J X i x) (near : CantorMass.Agree_d M i x y) :
    TraceHit_d M J X i y := by
  obtain_dep ⟨t,g,b,p,ti,tx,ig,tb,bp,px⟩ := hit
  exact ⟨t,g,b,p,ti,CantorMass.link tx near,ig,tb,bp,px⟩

include Z in
theorem trace_hit_unique_prefix {t t' : M.Domain} (ti : M.MemberSubset t i)
    (t'i : M.MemberSubset t' i) (tx : CantorMass.Agree_d M i t x)
    (t'x : CantorMass.Agree_d M i t' x) : t = t' := by
  apply Z.1.eq_of_same_members
  intro b
  constructor
  · intro h
    exact (t'x b (ti b h)).mpr ((tx b (ti b h)).mp h)
  · intro h
    exact (tx b (t'i b h)).mpr ((t'x b (t'i b h)).mp h)

include Z in
theoremₛ trace_tail_open (w P J X a : M.Domain) :
    ∃ U, (∀ x, M.mem x U ↔ M.mem x P ∧ TraceLateHit_d M w J X a x) ∧
      CantorMass.Open_d M w P U := by
  obtainₛ U,law := ⟪x ∈ P | traceLateHit_sat_l(w,J,X,a,x)⟫
  refine ⟨U,law,fun x hx => ((law x).mp hx).1,?_⟩
  intro x hx
  obtain_dep ⟨_,i,iw,late,hit⟩ := (law x).mp hx
  exact ⟨i,iw,fun y yp near => (law y).mpr ⟨yp,i,iw,late,trace_hit_congr hit near⟩⟩

include Z in
/-- Compactness bounds the hit levels of a literal clopen piece of a
tail open. This is internal, so it applies to nonstandard finite levels. -/
theorem trace_tail_compact (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    {C : M.Domain} (cl : CantorMass.Clopen_d M w P C)
    (cover : ∀ x, M.mem x C → TraceLateHit_d M w J X a x) :
    ∃ m, M.mem m w ∧ ∀ x, M.mem x C →
      ∃ i, M.mem i m ∧ ¬M.mem i a ∧ TraceHit_d M J X i x := by
  let ρ := (( (Definable.nilEnv J).push J).push X).push a
  let φ : BinarySchema 3 := {code := closedₛ traceEarlyTest_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read i y : φ.denote ρ i y ↔ TraceEarlyTest_d M J X a i y :=
    readₛ traceEarlyTest_sat_l M Z.1 ((ρ.push i).push y) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨m,hm,bound⟩ := CantorMass.sweep_formula Z hw power cl φ ρ (by
    intro x hx
    obtain_dep ⟨i,iw,late,hit⟩ := cover x hx
    exact ⟨i,iw,i,iw,fun y _ near => (read i y).mpr ⟨late,trace_hit_congr hit near⟩⟩)
  exact ⟨m,hm,fun x hx => by
    obtain_dep ⟨i,im,h⟩ := bound x hx
    exact ⟨i,im,(read i x).mp h⟩⟩

#print axioms trace_decode_book
#print axioms trace_hit_unique_prefix
#print axioms trace_tail_open
#print axioms trace_tail_compact
end Formalizations.MeetingMADNegativeInner