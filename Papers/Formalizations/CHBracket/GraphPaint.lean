import Formalizations.CHBracket.GraphCardinals

/-!
# All colourings in both directions

Encode a native colouring by the graph of its values on the square.
Conversely, totality and uniqueness let us read every internal relation
as a symmetric native colouring on the original vertex type.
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
variable {X Y : Type} {c d R : V.{0}.Domain}
  (v : Presents X c) (p : Presents Y d)

def Agrees (R : V.{0}.Domain) (f : PairColoring X Y) : Prop :=
  ∀ x y n, Edge_d I R (v.code x) (v.code y) (p.code n) ↔ f.color x y = n

theorem decode (r : Paint_d I d c R) : ∃ f, Agrees v p R f := by
  have get x y : ∃ n, Edge_d I R (v.code x) (v.code y) (p.code n) := by
    obtain ⟨t,ht,e⟩ := (r _ (v.point x) _ (v.point y)).1
    obtain ⟨n,rfl⟩ := (p.mem _).mp ht
    exact ⟨n,e⟩
  choose g e using get
  have label x y n : Edge_d I R (v.code x) (v.code y) (p.code n) ↔ g x y = n := by
    constructor
    · intro t
      exact p.inj ((r _ (v.point x) _ (v.point y)).2.2 _ (p.point _) _ (p.point n) (e x y) t)
    rintro rfl
    exact e x y
  have sym x y : g x y = g y x := (label x y _).mp
    ((r _ (v.point y) _ (v.point x)).2.1 _ (p.point _) (e y x))
  exact ⟨⟨g,sym⟩,label⟩

def colourGraph (f : PairColoring X Y) : V.{0}.Domain :=
  graph (fun i : X × X => pair (v.code i.1) (v.code i.2))
    (fun i => p.code (f.color i.1 i.2))

theorem agree (f : PairColoring X Y) : Agrees v p (colourGraph v p f) f := by
  intro x y n
  constructor
  · rintro ⟨t,ht,e⟩
    obtain ⟨⟨i,j⟩,eq,eq'⟩ := (entry _ _ _ _).mp e
    subst t
    obtain ⟨xi,yj⟩ := kpair_injective_l _ ht (pair_spec _ _)
    obtain rfl := v.inj xi
    obtain rfl := v.inj yj
    exact (p.inj eq').symm
  rintro rfl
  exact ⟨_,pair_spec _ _,(entry _ _ _ _).mpr ⟨(x,y),rfl,rfl⟩⟩

theorem encode (f : PairColoring X Y) : ∃ R, Paint_d I d c R ∧ Agrees v p R f := by
  have a := agree v p f
  refine ⟨_,?_,a⟩
  intro x hx y hy
  obtain ⟨i,rfl⟩ := (v.mem _).mp hx
  obtain ⟨j,rfl⟩ := (v.mem _).mp hy
  refine ⟨⟨_,p.point (f.color i j),(a i j _).mpr rfl⟩,?_,?_⟩
  · intro n hn e
    obtain ⟨k,rfl⟩ := (p.mem _).mp hn
    exact (a j i k).mpr ((f.symm _ _).trans ((a i j k).mp e))
  intro n hn m hm e g
  obtain ⟨k,rfl⟩ := (p.mem _).mp hn
  obtain ⟨l,rfl⟩ := (p.mem _).mp hm
  exact congrArg p.code (((a i j k).mp e).symm.trans ((a i j l).mp g))

end InfinitaryCombinatorics.Formalizations.CHBracket.Native
