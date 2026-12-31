import Formalizations.CHBracket.GraphMeasure
import Formalizations.CHBracket.GraphSpectrum

/-!
# Reading both background theories and the two-colour threshold

These equivalences use the full graph universe. We use functions on
unordered pairs for the sentences, and the library's exact-cardinality
bracket relations for the native statements.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Set Cardinal
open YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Constructible InfinitaryCombinatorics.Constructible.Universe
open InfinitaryCombinatorics.DoddJensen
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Forcing.Boolean (FirstUncountable_d NextCard_d)
open Object
theorem continuum_two :
    V.{0}.SatisfiesSentence continuumTwo ↔ (𝔠 : Cardinal.{0}) = Order.succ ℵ₁ := by
  rw [at_env _ naturals]
  have powers {P} (h : V.IsPowerSetOf P naturals) :
      V.Equinumerous I second P ↔ (𝔠 : Cardinal.{0}) = Order.succ ℵ₁ := by
    rw [two.equinumerous_iff (natPresentation.subsets h)]
    simp only [size_two,mk_set,mk_nat,two_power_aleph0,eq_comm]
  refine (continuumTwo_sat_l I zf.1 _).trans ⟨?_,?_⟩
  · rintro ⟨w,k,c,P,hw,hk,hc,hp,_,e⟩
    obtain ⟨rfl,rfl,rfl⟩ := sizes hw hk hc
    exact (powers hp).mp e
  intro h
  obtain ⟨P,hp⟩ := ZF.exists_powerSet zf naturals
  exact ⟨naturals,first,second,P,ordinals.omega,first_cardinal,second_cardinal,hp,
    second_cardinal.1,(powers hp).mpr h⟩

theorem labels {d : V.{0}.Domain} (h : PairPalette_d d) : Nonempty (Presents Bool d) := by
  obtain ⟨x,hx,y,hy,ne,all⟩ := h
  refine ⟨⟨fun b => if b then x else y,?_,?_⟩⟩
  · intro i j
    cases i <;> cases j <;> simp [ne,Ne.symm ne]
  intro z
  constructor
  · intro hz
    rcases all z hz with rfl|rfl
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩
  rintro ⟨i,rfl⟩
  cases i
  · exact hy
  exact hx

theorem literal_binary :
    V.{0}.SatisfiesSentence Unordered.binary ↔ ¬ BracketArrow.{0} (Order.succ ℵ₁) ℵ₁ 2 := by
  rw [Unordered.binary_at zf,at_env _ naturals,bracketArrow_iff size_two mk_bool,not_pairBracket_iff]
  refine (Object.binary_sat_l I zf.1 _).trans ⟨?_,?_⟩
  · rintro ⟨w,k,b,hw,hk,hb,d,_,p,h⟩
    obtain ⟨rfl,rfl,rfl⟩ := sizes hw hk hb
    obtain ⟨a⟩ := labels p
    exact (rainbow two a).mp h
  intro h
  obtain ⟨d,hd,t⟩ := Object.Sierpinski.two zf ordinals.omega
  obtain ⟨a⟩ := labels (d := d) t
  exact ⟨naturals,first,second,ordinals.omega,first_cardinal,second_cardinal,d,hd,t,
    (rainbow two a).mpr h⟩

theorem literal_strong :
    V.{0}.SatisfiesSentence Unordered.strong ↔ ¬ BracketArrow.{0} (Order.succ ℵ₁) ℵ₁ ℵ₀ :=
  (Unordered.strong_at zf).trans strong_iff

theorem binary_threshold :
    ¬ BracketArrow.{0} (Order.succ ℵ₁) ℵ₁ 2 ↔ (𝔠 : Cardinal.{0}) ≠ ℵ₁ := by
  rw [← literal_binary,Unordered.binary_at zf,Object.binary_at sg_project_zfc,notCH,
    neg_iff naturals,ch_iff]

end InfinitaryCombinatorics.Formalizations.CHBracket.Native
