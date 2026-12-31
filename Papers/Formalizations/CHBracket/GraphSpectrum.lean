import Formalizations.CHBracket.GraphPaint
import Formalizations.CHBracket.PairSentences

/-!
# Exact size, distinct endpoints and the full spectrum

Both directions read arbitrary subsets of the vertex type. The
cardinality comparison concerns their actual members.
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
variable {X Y : Type} {c d R : V.{0}.Domain} {f : PairColoring X Y}
  (v : Presents X c) (p : Presents Y d)

theorem size (s : Set X) : V.Equinumerous I first (v.ofSet s) ↔ #s = ℵ₁ := by
  rw [one.equinumerous_iff (v.elements s),size_one,eq_comm]

theorem hit (h : Agrees v p R f) (s : Set X) (n : Y) :
    Hit_d I R (v.ofSet s) (p.code n) ↔
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ f.color x y = n := by
  constructor
  · rintro ⟨i,hi,j,hj,ne,e⟩
    obtain ⟨x,hx,rfl⟩ := (v.inSet _ _).mp hi
    obtain ⟨y,hy,rfl⟩ := (v.inSet _ _).mp hj
    exact ⟨x,hx,y,hy,mt (congrArg v.code) ne,(h x y n).mp e⟩
  rintro ⟨x,hx,y,hy,ne,e⟩
  exact ⟨_,(v.belongs s x).mpr hx,_,(v.belongs s y).mpr hy,(fun e => ne (v.inj e)),(h x y n).mpr e⟩

include v p in
theorem rainbow : Rainbow_d I d first c ↔ ∃ f : PairColoring X Y, AllColors f ℵ₁ := by
  constructor
  · rintro ⟨T,paint,all⟩
    obtain ⟨g,h⟩ := decode v p paint
    exact ⟨g,fun s hs n => (hit v p h s n).mp
      (all _ (v.contained s) ((size v _).mpr hs) _ (p.point n))⟩
  rintro ⟨g,all⟩
  obtain ⟨T,paint,h⟩ := encode v p g
  refine ⟨T,paint,fun A sub eq n hn => ?_⟩
  obtain ⟨s,rfl⟩ := v.readSet sub
  obtain ⟨m,rfl⟩ := (p.mem n).mp hn
  exact (hit v p h s m).mpr (all s ((size v _).mp eq) m)

theorem strong_iff :
    V.{0}.SatisfiesSentence strong ↔ ¬ BracketArrow.{0} (Order.succ ℵ₁) ℵ₁ ℵ₀ := by
  rw [at_env _ naturals,bracketArrow_iff size_two mk_nat,not_pairBracket_iff]
  refine (strong_sat_l I zf.1 _).trans ⟨?_,?_⟩
  · rintro ⟨w,k,b,hw,hk,hb,t⟩
    obtain ⟨rfl,rfl,rfl⟩ := sizes hw hk hb
    exact (rainbow two natPresentation).mp t
  exact fun h => ⟨naturals,first,second,ordinals.omega,first_cardinal,second_cardinal,
    (rainbow two natPresentation).mpr h⟩

theorem question : V.{0}.SatisfiesSentence Object.question ↔ Question := by
  rw [question_iff_at naturals,notCH,neg_iff naturals,ch_iff,strong_iff]
  rfl

theorem literal : V.{0}.SatisfiesSentence Object.Unordered.question ↔ Question :=
  (Object.Unordered.question_at zf).trans question

end InfinitaryCombinatorics.Formalizations.CHBracket.Native
