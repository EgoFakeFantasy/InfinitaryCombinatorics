import Formalizations.CHBracket.MeasureCover
import Formalizations.CHBracket.LiftedFiltration
import Formalizations.CHBracket.QuotientSets

/-!
# Intersecting ground measure sets in the generic extension

At a strongly Ramsey source, the ground measure suffices even for new
families of size at most the first uncountable cardinal. For a merely
countably closed source we prove the bounded-array alternative.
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
variable {T : Lifted M A.length A.P.ω} {B X : M.Domain} {H : A.N.Domain}

def SmallFamily (H : A.N.Domain) :=
  A.N.CardinalLessOrEqual (pairing A.map.zfc) H (A.e A.P.X)

theorem small_cover (s : A.N.MemberSubset H (A.e B)) (sm : A.SmallFamily H)
    (a : ∃ x, M.mem x B) :
    ∃ J, M.MemberSubset J B ∧ SmallSet_d (pairing A.P.z) A.length J ∧
      A.N.MemberSubset H (A.e J) := by
  obtain ⟨_,b⟩ := a
  obtain ⟨f,k,c⟩ := Alternating.pad A.map.zfc (A.mem_iff.mpr b) s sm
  have p := A.ready.2.1
  obtain ⟨J,t,m,w⟩ := A.P.cover p A.last (A.P.unrestricted p A.last).2.1 A.gen A.map
    (SmallSet_d.ordinal A.P.z (A.P.first_lt p)) (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l A.map.zfc)) k)
  refine ⟨J,t,m,fun y h => ?_⟩
  obtain ⟨x,_,l⟩ := c y h
  exact w x y l

theorem small_bound (s : A.N.MemberSubset H (A.e A.length)) (sm : A.SmallFamily H) :
    ∃ β, M.mem β A.length ∧ A.N.MemberSubset H (A.e β) := by
  obtain ⟨J,t,⟨i,m,b⟩,w⟩ := A.small_cover s sm ⟨_,A.P.first_lt A.ready.2.1⟩
  obtain ⟨β,k,v⟩ := regular_cut A.P.z A.ready.2.1.2.1 m t b
  refine ⟨β,k,fun y h => ?_⟩
  obtain ⟨x,c,rfl⟩ := (A.map.full _ _).mp (w _ h)
  exact A.mem_iff.mpr (v _ c)

def Intersects (T : Lifted M A.length A.P.ω) :=
  ∀ H, A.N.MemberSubset H (A.e T.W.D) → A.SmallFamily H →
    ∃ L, M.mem L T.W.D ∧ ∀ Y, A.N.mem Y H → A.N.MemberSubset (A.e L) Y

theorem intersects (h : Short_d M T.W.U A.length) : A.Intersects T := by
  intro H s sm
  obtain ⟨_,t,m,j⟩ := A.small_cover s sm ⟨_,T.W.ultrafilter.1⟩
  obtain ⟨L,l,b⟩ := meet_family T.W h t m
  refine ⟨L,l,fun Y y x p => ?_⟩
  obtain ⟨a,k,rfl⟩ := (A.map.full _ _).mp (j _ y)
  obtain ⟨v,w,rfl⟩ := (A.map.full _ _).mp p
  exact A.mem_iff.mpr (b a k v w)

theorem array_bound {g} (m : M.mem g T.A.U) (u : Sequence_d M A.length g)
    (v : Subsets_d M A.length A.length g)
    (s : A.N.MemberSubset H (A.e A.length)) (sm : A.SmallFamily H) :
    ∃ L, M.mem L T.W.D ∧ ∀ i Y, A.N.mem i H → Rd_entry_d i Y (A.e g) →
      A.N.mem Y (A.e T.W.D) → A.N.MemberSubset (A.e L) Y := by
  obtain ⟨β,b,k⟩ := A.small_bound s sm
  obtain ⟨L,l,h⟩ := T.A.bounded_array m u v b
  refine ⟨L,l,fun i Y a e t x p => ?_⟩
  obtain ⟨j,r,rfl⟩ := (A.map.full _ _).mp (k _ a)
  obtain ⟨Z,q,rfl⟩ := (A.map.full _ _).mp t
  obtain ⟨y,d,rfl⟩ := (A.map.full _ _).mp p
  exact A.mem_iff.mpr (((h y).mp d).2 j r Z (A.entry_iff.mpr e) q)

end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
