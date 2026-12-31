import Formalizations.CHBracket.QuotientInside

/-!
# Changing the root of a quotient representative

In the extension a restriction to a prefix in the root generic is
equivalent to the original condition in the separative modification.
Thus a comparison obtained after one such restriction suffices for
the order used by the graded states.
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
variable {u v w p₀ q₀ r₀ a₀ b₀ : M.Domain}

theorem below_root (h : P.L.Tail t.G r) (k : t.G u) :
    ∃ x, P.L.Tail t.G x ∧ t.T.first.Le x r ∧ t.T.first.Le x u := by
  obtain ⟨x,e,xr,b,i,bu⟩ := P.L.one.strengthen t.gen h k
  obtain ⟨hx,xb⟩ := (P.L.single _ _).mp i
  have m := (t.gen.proper _ k).1
  exact ⟨x,e,xr,t.T.first.trans hx xb.1.1 (t.T.on_ground m) xb.2.1
    ((t.T.lower_order ((t.T.lower _).mpr xb.1) m).mp bu)⟩

theorem root_cone (h : P.L.Tail t.G r) (k : t.G u)
    (g : ∀ x, t.T.first.Has x → t.T.first.Le x r → t.T.first.Le x u → t.T.first.Le x s) :
    ConeAt_d (S := A.N) P.Q (A.e t.T.first.R) (A.e s) (A.e r) := by
  intro y hy yr
  obtain ⟨v,hv,rfl⟩ := (P.tail _).mp hy
  obtain ⟨x,hx,xv,xu⟩ := P.below_root hv k
  have m := P.L.one.has hx
  have xr := t.T.first.trans m (P.L.one.has hv) (P.L.one.has h) xv (A.entry_iff.mpr yr)
  exact ⟨A.e x,P.tail.read.mpr hx,A.entry_iff.mp xv,A.entry_iff.mp (g x m xr xu)⟩

theorem root_equiv (h : P.L.Tail t.G r) (k : t.G u) (m : t.T.first.Meet r u s) :
    P.L.Tail t.G s ∧ ConeAt_d (S := A.N) P.Q (A.e t.T.first.R) (A.e s) (A.e r) ∧
      ConeAt_d (S := A.N) P.Q (A.e t.T.first.R) (A.e r) (A.e s) := by
  obtain ⟨x,hx,xr,xu⟩ := P.below_root h k
  have l := P.L.one.upward t.gen hx m.1 (m.2.2.2 _ (P.L.one.has hx) xr xu)
  refine ⟨l,P.root_cone h k m.2.2.2,?_⟩
  intro y hy ys
  obtain ⟨v,hv,rfl⟩ := (P.tail _).mp hy
  have n := P.L.one.has hv
  exact ⟨A.e v,P.tail.read.mpr hv,A.entry_iff.mp (t.T.first.refl n),
    A.entry_iff.mp (t.T.first.trans n m.1 (P.L.one.has h) (A.entry_iff.mpr ys) m.2.1)⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
