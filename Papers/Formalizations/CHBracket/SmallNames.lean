import Formalizations.CHBracket.MeasureExtension
import Formalizations.CHBracket.ShortGround
import Formalizations.CHBracket.ShortReading
import Formalizations.CHBracket.ReflectTests

/-!
# Names for small sets of elements of any of the three transitive models

A new set of at most aleph-one many check values has a ground cover
and a reading relation in the same transitive model. We do not presume
that an external enumeration of the entire model is available in it.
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
variable {N K : M.Domain} {D X' : t.T.M₀.X.Domain}
    {Z : A.N.Domain}
open Axiomatization
variable {J : Cuts.TransitiveModel M}

structure SmallName (J : Cuts.TransitiveModel M) (X : M.Domain) (Z : A.N.Domain)
    (W β F : M.Domain) : Prop where
  small : SmallSet_d (pairing A.P.z) A.length W
  sub : M.MemberSubset W X
  above : A.N.MemberSubset Z (A.e W)
  domain : M.mem W J.U
  bound : M.mem β A.length
  table : M.mem F J.U
  reads : ∀ z, M.mem z W →
    (A.N.mem (A.e z) Z ↔ ∃ q, M.mem q β ∧ t.G q ∧ Rd_entry_d z q F)

include P in
theorem small_name (h : Short_d M J.U A.length) (v : M.MemberSubset A.length J.U)
    (i : M.MemberSubset X J.U) (a : ∃ x, M.mem x X)
    (s : A.N.MemberSubset Z (A.e X)) (sm : A.SmallFamily Z) :
    ∃ W β F, SmallName (t := t) J X Z W β F := by
  obtain ⟨W,k,m,g⟩ := A.small_cover s sm a
  obtain ⟨β,F,b,y,u⟩ := P.short_reading m Z
  have w : M.MemberSubset W J.U := fun _ l => i _ (k _ l)
  have d := J.short_set h m w
  have f := J.short_relation h A.ready.2.1 m (SmallSet_d.ordinal A.P.z b)
    w (fun _ l => v _ (A.P.ordinal.transitive _ b _ l)) y
  exact ⟨W,β,F,m,k,g,d,b,f,u⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
