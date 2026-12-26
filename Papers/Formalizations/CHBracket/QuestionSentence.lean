import Formalizations.CHBracket.ObjectStatement

/-!
# Sentences for the question and the two background theories

The existence of a full-spectrum colouring is a separate sentence.
It makes no continuum assumption. CH means that the power set of
the natural numbers is equipotent to the first uncountable ordinal.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Strong_d / strong_m () bound in M using I :=
  ⟪∃ w k c, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧
    nextCard_sat_l(k,c) ∧ rainbow_sat_l(w,k,c)⟫

set_predicate CH_d / ch_m () bound in M using I :=
  ⟪∃ w k P, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧
    Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_equinumerous_iff(k,P)⟫

set_predicate ContinuumTwo_d / continuumTwo_m () bound in M using I :=
  ⟪∃ w k c P, background_sat_l(w,k,c,P)⟫

end

def strong : Sentence := ⟨strong_m,strong_m_freeClosed⟩
def ch : Sentence := ⟨ch_m,ch_m_freeClosed⟩
def continuumTwo : Sentence := ⟨continuumTwo_m,continuumTwo_m_freeClosed⟩
def negate (s : Sentence) : Sentence := ⟨.neg s.formula,s.freeClosed⟩
def notCH : Sentence := negate ch
def question : Sentence := ⟨.imp notCH.formula strong.formula,notCH.freeClosed,strong.freeClosed⟩

abbrev add := YesMetaZFC.SetTheory.Theory.insert

def Undecided (T : YesMetaZFC.SetTheory.Theory) (s : Sentence) :=
  ¬ Derives T s ∧ ¬ Derives T (negate s)

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) (zf : M.Models ZF)
include zf

theorem first_unique {w k l} (a : FirstUncountable_d I w k)
    (b : FirstUncountable_d I w l) : k = l := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP zf) a.1.1 b.1.1 with h|h|h
  · exact h
  · exact (a.2.1 (b.2.2 k h)).elim
  exact (b.2.1 (a.2.2 l h)).elim

theorem next_unique {k c d} (a : NextCard_d I k c) (b : NextCard_d I k d) : c = d := by
  have no {x y} (p : NextCard_d I k x) (q : NextCard_d I k y) (mem : M.mem x y) : False :=
    p.1.2 k p.2.1 (ZF.equinumerous_of_cardinalLessOrEqual zf I
      (ZF.exists_inclusionInjection zf I (p.1.1.transitive k p.2.1)) (q.2.2 x mem))
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP zf) a.1.1 b.1.1 with h|h|h
  · exact h
  · exact (no a b h).elim
  exact (no b a h).elim

theorem continuum_ne_ch (h : ContinuumTwo_d I) : ¬ CH_d I := by
  obtain ⟨w,k,c,P,hw,hk,hc,hP,card⟩ := h
  rintro ⟨u,l,R,hu,hl,hR,eq⟩
  obtain rfl := Structure.IsOmega.eq_l zf.1 hw hu
  obtain rfl := first_unique I zf hk hl
  have pr : P = R := zf.1.eq_of_same_members P R fun x => (hP x).trans (hR x).symm
  subst R
  exact hc.1.2 k hc.2.1 (Structure.Equinumerous.trans zf I eq
    (Structure.Equinumerous.symm zf I card.2))

theorem noStrong_excludes (h : NoStrong_d I) : ¬ Strong_d I := by
  obtain ⟨w,k,c,P,⟨hw,hk,hc,_⟩,no⟩ := h
  rintro ⟨u,l,d,hu,hl,hd,yes⟩
  obtain rfl := Structure.IsOmega.eq_l zf.1 hw hu
  obtain rfl := first_unique I zf hk hl
  obtain rfl := next_unique I zf hc hd
  exact no yes

end

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
