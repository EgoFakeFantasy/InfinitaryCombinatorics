import Formalizations.CHBracket.MeasureSource
import Formalizations.CHBracket.MixedTransfer
import Formalizations.CHBracket.MeasureExtension

/-!
# Strongly Ramsey setups for individual colorings

The choice of source retains the actual rank segment and the short
closure of all three models. The pair of closure arguments applies
to the same two powers used to transfer the finite constraints.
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
open Axiomatization Axiomatization.Inside

def Strong := StrongAt_d M A.length

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)

structure Closed : Prop where
  source : Short_d M t.T.W.U A.length
  first : Short_d M t.T.A.U A.length
  second : Short_d M t.T.D.U A.length
  rank : ∃ V, V_d (pairing A.P.z) A.length V ∧ M.mem V t.T.W.U
  common : A.Intersects t.T

theorem closed (s : Short_d M t.T.W.U A.length)
    (r : ∃ V, V_d (pairing A.P.z) A.length V ∧ M.mem V t.T.W.U) : t.Closed :=
  ⟨s,fun _ m => (t.T.A.both_closed t.T.D m (s _ m)).1,
    fun _ m => (t.T.A.both_closed t.T.D m (s _ m)).2,r,A.intersects s⟩

end Setup

theorem closed_setup (h : A.Strong) {d c} (i : A.N.mem d (A.e A.P.ω))
    (a : ∃ n, A.N.mem n d) (u : Paint_d (pairing A.map.zfc) d (A.e A.length) c)
    {X} (l : Light_d (pairing A.P.z) A.length X) :
    ∃ e, A.e e = d ∧ ∃ t : A.Setup e c, M.mem X t.T.W.U ∧ t.Closed := by
  obtain ⟨e,k,rfl⟩ := (A.map.full _ _).mp i
  obtain ⟨_,j⟩ := a
  obtain ⟨n,b,_⟩ := (A.map.full _ _).mp j
  obtain ⟨B,R,L,F,p⟩ := A.P.presentation A.ready.2.1 A.last
  obtain ⟨W,w,v,r⟩ := Palette.normalize A.P A.last A.gen A.map A.ready k b u p
  obtain ⟨Y,y,q,x,m⟩ := together A.P.z h.1 w l
  obtain ⟨T,s,rfl,rfl,rfl,o,z⟩ := A.P.short_lift h A.last p (transitive_light A.P.z h.1 y m)
  let table : T.Paint e := ⟨k,⟨W,T.W.down s q⟩,v⟩
  obtain ⟨C⟩ := T.tables
  obtain ⟨π⟩ := C.hom
  obtain ⟨H,g⟩ := C.handles π table
  let t : A.Setup e c := ⟨⟨n,b⟩,u,T,F,p,
    p.generic (z := A.P.z) (A.P.stable A.last).1.order A.gen,table,r,C,π,H,g⟩
  exact ⟨e,rfl,t,T.W.down s x,t.closed o z⟩

def FullTransfer :=
  ∀ d, A.N.mem d (A.e A.P.ω) → (∃ a, A.N.mem a d) →
    ∀ c, Paint_d (pairing A.map.zfc) d (A.e A.length) c →
      ∀ X, Light_d (pairing A.P.z) A.length X →
        ∃ e, A.e e = d ∧ ∃ t : A.Setup e c, M.mem X t.T.W.U ∧
          t.Closed ∧ ∃ P : t.Product, ∃ H, P.Transfers H

theorem full_transfer (h : A.Strong) : A.FullTransfer := by
  intro d i a c p _ l
  obtain ⟨e,r,t,x,z⟩ := A.closed_setup h i a p l
  obtain ⟨P⟩ := t.product
  exact ⟨e,r,t,x,z,P,P.transfers⟩

end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
