import Formalizations.CHBracket.DiagonalTransfer
import Formalizations.CHBracket.DiagonalOpen
import Formalizations.CHBracket.PackingRoot

/-!
# Returning all the listed patterns on a common base

First decide a root in the generic. Then take a tail of the
previously chosen diagonal. The base and the column interpretation
do not change with the state or the grade.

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

variable {J₀ V₀ : A.N.Domain} {L L₀ Z₀ : M.Domain}
variable {F G O Q R h a' b' : A.N.Domain}
open Lifted.Tables Lifted.Tables.Pattern Transfer
variable {N E I D₀ W₀ F₀ Y₀ g₀ u₀ : M.Domain}
variable {n r' i' f g U' V' H' : A.N.Domain}
variable {S₀ : M.Domain → Prop}

namespace Decoded
variable {P : t.Product} (o : P.Decoded H Z J₀ Y D)

include o in
theorem answers (pal : M.MemberSubset Y₀ d)
    (sum : t.C.source.Sum t.H Y₀ F₀) (tr : P.Trace F₀ U)
    (base : t.BaseAt L V₀) (sub : M.MemberSubset L L₀)
    (good : Certified t.table D t.C Y₀ S₀ L₀)
    (m : M.mem r A.length)
    (pat : t.C.Pattern b N E I D₀ W₀) (gb : t.G b)
    (supp : Supported S₀ N E I D₀ W₀)
    (cor : P.Corners W₀ D₀ Z (A.e r) U) :
    t.Offers V₀ (fun i => Rd_entry_d (A.e i) (A.e r) J₀ →
      Returned t.T t.table t.G Y₀ N E I D₀ W₀ i) := by
  obtain ⟨X,l,j⟩ := t.T.columns D m
  have col : Recorded D X r := fun i a p q =>
    (l i p).trans ((and_iff_right a).trans (and_iff_right q))
  have rect : Rect t.T X D₀ W₀ F₀ P.L t.G := by
    intro p x s v e k u
    have hp := P.tail.read.mpr v
    have hs := (P.L.tail_iff (pat.nodes.bound_l u).2 (pat.root _ _ u)).mpr gb
    obtain ⟨q,a,w⟩ := P.pair v hs
    have c := (j _ (P.L.one.has v)).mp e
    have b := (P.recovered o.columns _ _ (A.mem_iff.mpr m) hp).mp (A.cell_iff.mp c)
    exact (P.trace_iff tr a w).mp
      (cor _ _ k u _ hp ((o.refines _ (A.mem_iff.mpr m) _ hp).1 b) _ w)
  obtain ⟨_,_,_,_,v,s⟩ := t.C.project_colours t.π t.table t.handles.1 pal
  have a := t.C.source.sum_unique s sum ▸ t.π.range v
  obtain ⟨g,k,y⟩ := pat.bound X P.L t.gen gb a rect
  obtain ⟨B,z,_,f⟩ := pat.apply_transfer t.table pal X y.1
    (fun _ _ => pat.collision t.table pal X t.handles.1 sum y)
  obtain ⟨W,w,e,t'⟩ := base.offer sub
    (good r g m y.1 X col _ _ _ _ _ _ pat supp ⟨B,z,f⟩)
  refine ⟨_,w,e,fun i h u => ?_⟩
  have i₀ := (t.T.W.internal _ w).2 _ h
  obtain ⟨q,b',c⟩ := P.actual_mark o.marked i₀ m u
  obtain ⟨p,b'',u',n⟩ := t.gen.directed _ _ k b'
  have test : Trial_d (S := M) t.T.ground.B t.T.ground.R X.val g i p :=
    ⟨(t.gen.proper _ b'').1,u',q,(t.gen.proper _ b').1,
      (l _ _).mpr ⟨i₀,(t.gen.proper _ b').1,c⟩,n⟩
  obtain ⟨_,v',ok⟩ := t' _ h p test
  exact pat.returned t.table v' ok t.gen b''

end Decoded

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
