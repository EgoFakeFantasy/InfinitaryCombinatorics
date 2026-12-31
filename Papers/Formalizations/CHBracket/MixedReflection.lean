import Formalizations.CHBracket.RankedReadings
import Formalizations.CHBracket.MeasureAbove
import Formalizations.CHBracket.ShortReading

/-!
# Reflection for a new list of up to aleph-one many open tests
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

namespace Product
variable {t : A.Setup d c} (P : t.Product)
variable {p q B U V H W : A.N.Domain} {r s x y z a b i j X Y : M.Domain}
open Axiomatization
variable {F β : M.Domain}
open Palette Cuts.Reflection
variable (D : t.T.M₀.X.Domain)

theorem reflects_ranked (closed : t.Ranked) :
    Reflects_d (pairing A.map.zfc) (A.e A.length) (A.e A.P.X) (A.e t.T.W.D)
      P.G P.Q (A.e t.T.first.R) (A.e D.val) (A.e (t.T.A.j D).val) := by
  intro H L sub sm m p k v
  obtain ⟨s,g,rfl⟩ := (P.tail _).mp k
  obtain ⟨Y,l,rfl⟩ := (A.map.full _ _).mp m
  obtain ⟨X,x,h⟩ := A.small_bound sub sm
  have a := SmallSet_d.ordinal A.P.z x
  obtain ⟨β,F,b,e,w⟩ := P.short_reading a H
  have f := closed.ordinal_relation x b e
  obtain ⟨i,r,q⟩ := P.L.reflect (A := D) (F := ⟨_,f⟩) t.gen l x b g
    (fun j y c => P.demands D v ((w j y).mpr c))
  refine ⟨_,A.mem_iff.mpr r,(P.accepts D h).mpr ?_⟩
  intro j y
  have n := A.mem_iff.mp (h _ y)
  exact q _ n ((w j n).mp y)

theorem reflects (closed : t.Closed) :
    Reflects_d (pairing A.map.zfc) (A.e A.length) (A.e A.P.X) (A.e t.T.W.D)
      P.G P.Q (A.e t.T.first.R) (A.e D.val) (A.e (t.T.A.j D).val) :=
  P.reflects_ranked D closed.ranked

theorem select (closed : t.Closed) {U B : A.N.Domain}
    (sub : A.N.MemberSubset H (A.e A.length)) (sm : A.SmallFamily H)
    (l : A.N.MemberSubset U (A.e t.T.W.D)) (small : A.SmallFamily U)
    (a : A.N.MemberSubset B (A.e A.length)) (b : A.SmallFamily B)
    (k : A.N.mem p P.Q) (v : DenseRows_d (S := A.N) P.Q (A.e t.T.first.R)
      (A.e (t.T.A.j D).val) (A.e A.length) H p) :
    ∃ j, A.N.mem j (A.e A.length) ∧ (∀ Y, A.N.mem Y U → A.N.mem j Y) ∧
      (∀ i, A.N.mem i B → A.N.mem i j) ∧ Accepts_d (S := A.N) P.G (A.e D.val) j H := by
  obtain ⟨L,u,w,r⟩ := (t.large_sets closed).2 U B l a small b
  obtain ⟨j,m,e⟩ := P.reflects D closed H L sub sm u p k v
  exact ⟨j,((t.large_sets closed).1 L u).1 _ m,fun _ y => w _ y _ m,fun _ i => r _ i _ m,e⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
