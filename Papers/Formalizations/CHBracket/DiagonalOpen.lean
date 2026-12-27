import Formalizations.CHBracket.DiagonalBase
import Formalizations.CHBracket.DiagonalConflicts
import Formalizations.CHBracket.MixedStates
import Formalizations.CHBracket.IndexedOpen

/-!
# A common base for open reflection and separation

The same base works for every pair of labels. It can be thinned
further by any given member of the measure, leaving room for
other families of tests.

Haoxuan Ye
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
open Axiomatization.Inside Cuts.Reading

variable {J₀ V₀ : A.N.Domain} {L L₀ : M.Domain}

structure Decoded (H Z J : A.N.Domain) (Y : M.Domain) (D : t.T.M₀.X.Domain) : Prop where
  columns : P.Columns H Y D
  refines : Refines_d (S := A.N) (A.e A.length) P.Q (A.e t.T.first.R) Z (A.e Y)
  marked : Marked_d (S := A.N) (A.e A.length) P.G (A.e D.val) J

theorem decode (cl : t.Ranked) (g : P.Graph H) (m : M.mem Y t.T.A.U)
    (r : Refines_d (S := A.N) (A.e A.length) P.Q (A.e t.T.first.R) Z (A.e Y)) :
    ∃ J D, P.Decoded H Z J Y D := by
  obtain ⟨D,h⟩ := P.columns_ranked cl g m
  obtain ⟨J,l⟩ := marking A.map.zfc (A.e A.length) P.G (A.e D.val)
  exact ⟨_,_,h,r,l⟩

namespace Decoded
variable {P : t.Product} (o : P.Decoded H Z J₀ Y D)
include o

theorem open_columns : P.OpenColumns H Z J₀ := by
  refine ⟨Cuts.Reading.reflect P.sq.factors A.regular.1.1.transitive
    t.measure_values o.refines (P.recovered o.columns) o.marked o.columns.2.1,?_⟩
  intro r m
  obtain ⟨X,B,_,f,u,w,v⟩ := o.columns.2.2 _ m
  exact ⟨X,B,u,fun _ h => (w _ h).trans (o.marked _ h _ (A.mem_iff.mpr m)).symm,
    fun _ _ => P.rectangle o.refines m f,v⟩

theorem separates (g : t.BaseAt L V₀)
    (u : M.MemberSubset L L₀) (z : t.T.ClearRows D L₀) :
    Separates_d (S := A.N) (A.e A.length) V₀ P.Q (A.e t.T.first.R) Z J₀ := by
  intro r m' s n' bad
  obtain ⟨r,m,rfl⟩ := (A.map.full _ _).mp m'
  obtain ⟨s,n,rfl⟩ := (A.map.full _ _).mp n'
  obtain ⟨W,w,h⟩ := P.L.separate_using (X := D) t.gen (fun W => A.N.mem (A.e W) V₀)
    (fun x k b => by
      obtain ⟨Y,_,a,e⟩ := g.offer u (z _ _ _ k m n b)
      exact ⟨Y,a,e⟩) m n (fun x k e f =>
        bad ⟨_,P.tail.read.mpr k,P.column_open o.columns o.refines m k e,
          P.column_open o.columns o.refines n k f⟩)
  refine ⟨_,w,?_⟩
  intro i j' a b
  obtain ⟨i,j,rfl⟩ := (A.map.full _ _).mp j'
  have l := t.measure_values _ (g.included _ w) _ (A.mem_iff.mpr j)
  exact h i j (P.actual_mark o.marked (A.mem_iff.mp l) m a)
    (P.actual_mark o.marked (A.mem_iff.mp l) n b)

theorem data (g : t.BaseAt L V₀) (u : M.MemberSubset L L₀) (z : t.T.ClearRows D L₀) :
    Pool.ReflectionData (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e A.length) V₀
      P.Q (A.e t.T.first.R) Z J₀ (A.e d) (A.e t.table.first) c := by
  refine ⟨A.map.nat,A.map.first,A.regular,A.mem_iff.mpr (A.P.first_lt A.ready.2.1),
    g.large,P.sq.factors,P.actual_colours,o.separates g u z,?_⟩
  intro N n U B l V v
  exact o.open_columns.1 N n U B l V (g.included _ v)

end Decoded

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
