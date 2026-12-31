import Formalizations.CHBracket.PairSpectrum
import Formalizations.CHBracket.BinarySpectrum
import Formalizations.CHBracket.OrderedGraph

/-!
# Function and relation versions agree in ZF

A nonempty palette provides the diagonal fill. There are no choices of
a well-order or of an external enumeration of pairs.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace Unordered
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Strong_d / strong_m () bound in M using I :=
  ⟪∃ w k c, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧
    nextCard_sat_l(k,c) ∧ spectrum_sat_l(w,k,c)⟫

set_predicate Binary_d / binary_m () bound in M using I :=
  ⟪∃ w k c, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧
    nextCard_sat_l(k,c) ∧ ∃ d ∈ w, pairPalette_sat_l(d) ∧ spectrum_sat_l(d,k,c)⟫

set_predicate Finite_d / finite_m () bound in M using I :=
  ⟪∃ w k c E, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧
    nextCard_sat_l(k,c) ∧ space_sat_l(E,c) ∧ ∀ d ∈ w, twoBound_sat_l(d,k,c,E)⟫

variable (zf : M.Models ZF)
variable {w k c d E a : M.Domain}

theorem spectrum_iff (ha : M.mem a d) :
    Spectrum_d (canonical zf) d k c ↔ Rainbow_d (canonical zf) d k c := by
  let J := canonical zf
  constructor
  · rintro ⟨E,s,F,hf,all⟩
    obtain ⟨R,paint,e⟩ := to_relation zf s hf ha
    exact ⟨R,paint,fun A sub eq n hn =>
      (takes_iff J zf s e sub hn).mp (all A sub eq n hn)⟩
  rintro ⟨R,paint,all⟩
  obtain ⟨E,s⟩ := space zf c
  obtain ⟨F,hf,e⟩ := to_function J zf s paint
  exact ⟨E,s,F,hf,fun A sub eq n hn =>
    (takes_iff J zf s e sub hn).mpr (all A sub eq n hn)⟩

theorem bound_iff (s : Space_d E c) :
    TwoBound_d (canonical zf) d k c E ↔ Bound_d (canonical zf) d k c := by
  let J := canonical zf
  constructor
  · intro h pos R paint
    obtain ⟨F,hf,e⟩ := to_function J zf s paint
    obtain ⟨A,sub,eq,x,hx,y,hy,r⟩ := h pos F hf
    exact ⟨A,sub,eq,x,hx,y,hy,(restricted_iff J zf s e sub hx hy).mp r⟩
  rintro h ⟨x,hx⟩ F hf
  obtain ⟨R,paint,e⟩ := to_relation zf s hf hx
  obtain ⟨A,sub,eq,a,ha,b,hb,r⟩ := h ⟨x,hx⟩ R paint
  exact ⟨A,sub,eq,a,ha,b,hb,(restricted_iff J zf s e sub ha hb).mpr r⟩

theorem strong_iff : Strong_d (canonical zf) ↔ Object.Strong_d (canonical zf) := by
  constructor
  · rintro ⟨w,k,c,hw,hk,hc,h⟩
    obtain ⟨a,_,ha⟩ := hw.1.1
    exact ⟨w,k,c,hw,hk,hc,(spectrum_iff zf ha).mp h⟩
  rintro ⟨w,k,c,hw,hk,hc,h⟩
  obtain ⟨a,_,ha⟩ := hw.1.1
  exact ⟨w,k,c,hw,hk,hc,(spectrum_iff zf ha).mpr h⟩

theorem binary_iff : Binary_d (canonical zf) ↔ Object.Binary_d (canonical zf) := by
  constructor
  · rintro ⟨w,k,c,hw,hk,hc,d,hd,p,h⟩
    obtain ⟨a,ha,q⟩ := p
    exact ⟨w,k,c,hw,hk,hc,d,hd,⟨a,ha,q⟩,(spectrum_iff zf ha).mp h⟩
  rintro ⟨w,k,c,hw,hk,hc,d,hd,p,h⟩
  obtain ⟨a,ha,q⟩ := p
  exact ⟨w,k,c,hw,hk,hc,d,hd,⟨a,ha,q⟩,(spectrum_iff zf ha).mpr h⟩

theorem finite_iff : Finite_d (canonical zf) ↔ FiniteTheorem_d (canonical zf) := by
  constructor
  · rintro ⟨w,k,c,E,hw,hk,hc,s,h⟩
    exact ⟨w,k,c,hw,hk,hc,fun d hd => (bound_iff zf s).mp (h d hd)⟩
  rintro ⟨w,k,c,hw,hk,hc,h⟩
  obtain ⟨E,s⟩ := space zf c
  exact ⟨w,k,c,E,hw,hk,hc,s,fun d hd => (bound_iff zf s).mpr (h d hd)⟩

end Unordered

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
