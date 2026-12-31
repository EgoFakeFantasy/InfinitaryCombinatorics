import Formalizations.CHBracket.QuotientSquare
import Formalizations.CHBracket.MixedPalette
import Formalizations.CHBracket.QuotientPair
import Formalizations.CHBracket.QuotientSets

/-!
# Internal carriers for the tail, its square and the synchronized pairs

The square in the chosen extension is constructed by Cartesian
product and Separation. Every condition of the square pulls back
to a pair of surviving ground conditions.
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

structure Product {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c) where
  L : t.C.Roots
  G : A.N.Domain
  Q : A.N.Domain
  Y : A.N.Domain
  B : A.N.Domain
  V : A.N.Domain
  filter : A.Represents G t.G
  tail : A.Represents Q (L.Tail t.G)
  sync : A.Represents Y (L.Sync t.G)
  sq : Square (S := A.N) Q (A.e t.T.first.R) B V

theorem product : Nonempty t.Product := by
  obtain ⟨L⟩ := t.C.roots
    (t.repr.ordered (z := A.P.z) (A.P.stable A.last).1.order)
  obtain ⟨X,x⟩ := A.filter_set
  obtain ⟨G,g⟩ := x.image t.F
  obtain ⟨Q,q⟩ := g.preimage L.X
  obtain ⟨Y,y⟩ := g.preimage L.Y
  have o : Poset_d (S := A.N) Q (A.e t.T.first.R) := by
    refine ⟨?_,?_,?_⟩
    · intro p h
      obtain ⟨a,m,rfl⟩ := (q _).mp h
      exact A.entry_iff.mp (t.T.first.refl (L.one.has m))
    · intro p h r l s u i j
      obtain ⟨_,m,rfl⟩ := (q _).mp h
      obtain ⟨_,n,rfl⟩ := (q _).mp l
      obtain ⟨_,k,rfl⟩ := (q _).mp u
      exact A.entry_iff.mp (t.T.first.trans (L.one.has m) (L.one.has n) (L.one.has k)
        (A.entry_iff.mpr i) (A.entry_iff.mpr j))
    intro p h r l i j
    obtain ⟨_,m,rfl⟩ := (q _).mp h
    obtain ⟨_,n,rfl⟩ := (q _).mp l
    exact congrArg A.e (t.T.first.anti (L.one.has m) (L.one.has n)
      (A.entry_iff.mpr i) (A.entry_iff.mpr j))
  obtain ⟨B,V,b⟩ := square A.map.zfc o
  exact ⟨⟨L,G,Q,Y,B,V,g,q,y,b⟩⟩

namespace Product
variable {t : A.Setup d c} (P : t.Product) {p q : A.N.Domain} {r s x y z : M.Domain}

theorem order : Poset_d (S := A.N) P.B P.V := P.sq.poset A.map.zfc

theorem pair (m : P.L.Tail t.G r) (n : P.L.Tail t.G s) :
    ∃ p, A.N.mem p P.B ∧ KPair_d A.N p (A.e r) (A.e s) := by
  obtain ⟨p,h⟩ := (pairing A.map.zfc).total (A.e r) (A.e s)
  exact ⟨p,(P.sq.pairs _).mpr ⟨_,P.tail.read.mpr m,_,P.tail.read.mpr n,h⟩,h⟩

theorem parts (m : A.N.mem p P.B) :
    ∃ r s, P.L.Tail t.G r ∧ P.L.Tail t.G s ∧ KPair_d A.N p (A.e r) (A.e s) := by
  obtain ⟨a,i,b,j,k⟩ := (P.sq.pairs _).mp m
  obtain ⟨r,l,rfl⟩ := (P.tail _).mp i
  obtain ⟨s,n,rfl⟩ := (P.tail _).mp j
  exact ⟨r,s,l,n,k⟩

theorem le (m : A.N.mem p P.B) (n : A.N.mem q P.B)
    (l : KPair_d A.N p (A.e r) (A.e s)) (k : KPair_d A.N q (A.e x) (A.e y)) :
    Rd_entry_d p q P.V ↔ t.T.first.Le r x ∧ t.T.first.Le s y :=
  (P.sq.le m n l k).trans (and_congr A.entry_iff.symm A.entry_iff.symm)

theorem synced (h : P.L.Sync t.G z) : A.N.mem (A.e z) P.B := by
  obtain ⟨r,s,k,_⟩ := (t.C.car _).mp (P.L.two.has h)
  obtain ⟨i,j⟩ := P.L.components h k
  exact (P.sq.pairs _).mpr ⟨_,P.tail.read.mpr i,_,P.tail.read.mpr j,A.pair_iff.mp k⟩

theorem dense (m : A.N.mem p P.B) : ∃ q, A.N.mem q P.Y ∧ A.N.mem q P.B ∧ Rd_entry_d q p P.V := by
  obtain ⟨r,s,i,j,k⟩ := P.parts m
  obtain ⟨z,x,y,g,l,v,w⟩ := P.L.synchronize t.gen i j
  exact ⟨_,P.sync.read.mpr g,P.synced g,(P.le (P.synced g) m (A.pair_iff.mp l) k).mpr ⟨v,w⟩⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
