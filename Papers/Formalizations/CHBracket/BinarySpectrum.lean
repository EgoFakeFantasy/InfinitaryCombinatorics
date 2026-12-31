import Formalizations.CHBracket.BothColours
import Formalizations.CHBracket.FiniteHomogeneous

/-!
# Sierpiński's theorem in the original language

The internal ordinal with exactly two elements is the palette. A full
spectrum for that palette is equivalent to the failure of CH.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate PairPalette_d / pairPalette_m (d) in M using I :=
  ⟪∃ a ∈ d, ∃ b ∈ d, ¬ Formula.satisfies_extensionalEq_iff_eq(a,b) ∧
    ∀ n ∈ d, Formula.satisfies_extensionalEq_iff_eq(n,a) ∨
      Formula.satisfies_extensionalEq_iff_eq(n,b)⟫

set_predicate Binary_d / binary_m () bound in M using I :=
  ⟪∃ w k c, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧
    nextCard_sat_l(k,c) ∧ ∃ d ∈ w, pairPalette_sat_l(d) ∧ rainbow_sat_l(d,k,c)⟫

end

def binaryStrong : Sentence := ⟨binary_m,binary_m_freeClosed⟩

variable {M : Structure.{1}} (z : M.Models ZFC)
open Object.Sierpinski

theorem binary_of_notCH (h : ¬ CH_d (canonical (ZFC.models_zf_l z))) :
    Binary_d (canonical (ZFC.models_zf_l z)) := by
  have zf := ZFC.models_zf_l z
  let I := canonical zf
  obtain ⟨w,k,c,hw,hk,hc⟩ := cardinals I zf
  obtain ⟨P,hp⟩ := ZF.exists_powerSet zf w
  obtain ⟨f,hf⟩ := reals_injection I z hw hk hc hp h
  obtain ⟨d,hd,a,ha,b,hb,ne,ab⟩ := two zf hw
  obtain ⟨R,r⟩ := graph zf w f c d a b
  refine ⟨w,k,c,hw,hk,hc,d,hd,⟨a,ha,b,hb,ne,ab⟩,R,paint I ha hb r,?_⟩
  exact fun _ hs eq => hits I z hw hk hc.1.1 hp hf ab r hs eq

theorem binary_excludes_ch (t : Binary_d (canonical (ZFC.models_zf_l z))) :
    ¬ CH_d (canonical (ZFC.models_zf_l z)) := by
  have zf := ZFC.models_zf_l z
  obtain ⟨w,k,c,hw,hk,hc,d,hd,⟨a,ha,b,hb,ne,_⟩,R,p,all⟩ := t
  intro h
  obtain ⟨A,s,e,m,hm,hom⟩ := finite_homogeneous z hw hk hc h
    ((hw.isOrdinal (ZF.modelsKP zf)).transitive d hd) ha p
  have same u (hu : M.mem u d) : u = m := by
    obtain ⟨x,hx,y,hy,diff,g⟩ := all A s e u hu
    exact (p x (s x hx) y (s y hy)).2.2 _ hu _ hm g (hom _ hx _ hy diff)
  exact ne ((same _ ha).trans (same _ hb).symm)

include z in
theorem binary_at : M.SatisfiesSentence binaryStrong ↔ M.SatisfiesSentence notCH := by
  have zf := ZFC.models_zf_l z
  let I := canonical zf
  let a := M.nonempty.some
  rw [notCH,neg_iff a,at_env binaryStrong a,at_env ch a]
  exact (binary_sat_l I zf.1 _).trans
    ((show Binary_d I ↔ ¬ CH_d I from ⟨binary_excludes_ch z,binary_of_notCH z⟩).trans
      (not_congr (ch_sat_l I zf.1 _)).symm)

theorem binary_iff_notCH : Derives ZFC (iffSentence binaryStrong notCH) := by
  apply LargeModels.complete (.zf .extensionality)
  exact fun _ n => (iff_at _ _).mpr (binary_at n)

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
