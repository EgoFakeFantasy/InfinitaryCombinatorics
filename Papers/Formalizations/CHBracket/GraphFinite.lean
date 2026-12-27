import Formalizations.CHBracket.GraphSpectrum

/-!
# Reading the finite theorem in the canonical graph model

The natural ordinal n is presented by Fin n. A single chosen subset
and the same two labels work for all its edges.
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
def palette (n : ℕ) : Presents (Fin n) (natPresentation.code n) where
  code i := natPresentation.code i.val
  inj _ _ e := Fin.ext (natPresentation.inj e)
  mem z := by
    constructor
    · intro hz
      have m := (ordinals.omega.isOrdinal (ZF.modelsKP zf)).transitive _
        (natPresentation.point n) _ hz
      obtain ⟨i,rfl⟩ := (natPresentation.mem _).mp m
      exact ⟨⟨i,nat_lt.mp hz⟩,rfl⟩
    rintro ⟨i,rfl⟩
    exact nat_lt.mpr i.isLt

variable {X Y : Type} {c d R : V.{0}.Domain} {f : PairColoring X Y}
  (v : Presents X c) (p : Presents Y d)

theorem covered (h : Agrees v p R f) (s : Set X) (a b : Y) :
    Covered_d I R (v.ofSet s) (p.code a) (p.code b) ↔ UsesTwo f s a b := by
  constructor
  · intro l x hx y hy ne
    exact (l _ ((v.belongs _ _).mpr hx) _ ((v.belongs _ _).mpr hy)
      (fun e => ne (v.inj e))).imp (h x y a).mp (h x y b).mp
  intro l i hi j hj ne
  obtain ⟨x,hx,rfl⟩ := (v.inSet _ _).mp hi
  obtain ⟨y,hy,rfl⟩ := (v.inSet _ _).mp hj
  exact (l x hx y hy (mt (congrArg v.code) ne)).imp (h x y a).mpr (h x y b).mpr

include v p in
theorem bound : Bound_d I d first c ↔ (Nonempty Y → TwoBound X Y ℵ₁) := by
  constructor
  · rintro l ⟨t⟩ g
    obtain ⟨T,paint,h⟩ := encode v p g
    obtain ⟨A,sub,eq,i,hi,j,hj,r⟩ := l ⟨_,p.point t⟩ T paint
    obtain ⟨s,rfl⟩ := v.readSet sub
    obtain ⟨a,rfl⟩ := (p.mem _).mp hi
    obtain ⟨b,rfl⟩ := (p.mem _).mp hj
    exact ⟨s,(size v _).mp eq,a,b,(covered v p h s a b).mp r⟩
  rintro l ⟨t,ht⟩ T paint
  obtain ⟨y,_⟩ := (p.mem _).mp ht
  obtain ⟨g,h⟩ := decode v p paint
  obtain ⟨s,hs,a,b,r⟩ := l ⟨y⟩ g
  exact ⟨_,v.contained s,(size v _).mpr hs,_,p.point a,_,p.point b,
    (covered v p h s a b).mpr r⟩

theorem finite_iff : V.{0}.SatisfiesSentence twoColors ↔ FiniteBound OmegaTwo := by
  rw [at_env _ naturals]
  refine (finiteTheorem_sat_l I zf.1 _).trans ⟨?_,?_⟩
  · rintro ⟨w,k,b,hw,hk,hb,h⟩ n hn
    obtain ⟨rfl,rfl,rfl⟩ := sizes hw hk hb
    exact (bound two (palette n)).mp (h _ (natPresentation.point n)) ⟨⟨0,hn⟩⟩
  intro h
  refine ⟨naturals,first,second,ordinals.omega,first_cardinal,second_cardinal,fun n hn => ?_⟩
  obtain ⟨l,rfl⟩ := (natPresentation.mem _).mp hn
  apply (bound two (palette l)).mpr
  rintro ⟨i⟩
  exact h l i.pos

theorem literal_finite :
    V.{0}.SatisfiesSentence Object.Unordered.finite ↔ FiniteBound OmegaTwo :=
  (Object.Unordered.finite_at zf).trans finite_iff

end InfinitaryCombinatorics.Formalizations.CHBracket.Native
