import Formalizations.CHBracket.IndexedBounds
import Formalizations.CHBracket.SmallOpen
import Formalizations.CHBracket.RankedRelations

/-!
# Reading indexed and countable families of generators

The ground index for a family may have length κ. Its bounded part
suffices for every small subfamily in the extension. For countable
families even the index can be constructed after taking a proper cover.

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

variable {I : M.Domain}

include P in
theorem indexed_name (h : t.Ranked) (index : t.T.M₁.Indexed A.length X I)
    (a : ∃ x, M.mem x X) (s : A.N.MemberSubset Z (A.e X)) (sm : A.SmallFamily Z) :
    ∃ W β F, SmallName (t := t) t.T.M₁ X Z W β F := by
  obtain ⟨Y,k,m,g⟩ := A.small_cover s sm a
  obtain ⟨α,W,l,u,v,b,r⟩ := index.cover A.ready.2.1.2.1
    (fun _ => t.T.M₁.down t.T.A.contains) k m
  obtain ⟨β,F,q,e,w⟩ := P.short_reading b Z
  refine ⟨W,β,F,b,v,?_,r.set,q,h.indexed_relation l q r e,w⟩
  intro y i
  obtain ⟨x,d,rfl⟩ := (A.map.full _ _).mp (g y i)
  exact A.mem_iff.mpr (u _ d)

include P in
theorem countable_name (h : t.Ranked) (sub : M.MemberSubset X t.T.M₁.U)
    (s : A.N.MemberSubset Z (A.e X))
    (sm : A.N.CardinalLessOrEqual (pairing A.map.zfc) Z (A.e A.P.ω)) :
    ∃ W β F, SmallName (t := t) t.T.M₁ X Z W β F := by
  obtain ⟨r,p⟩ := A.P.stable A.last
  obtain ⟨Y,k,m,g⟩ := proper_set_cover_l r.order A.P.z A.gen A.P.hw p
    (A.P.base A.last A.gen) A.e A.map.checks s sm
  have small : SmallSet_d (pairing A.P.z) A.length Y := ⟨_,t.T.wk,m⟩
  obtain ⟨β,F,q,e,u⟩ := P.short_reading small Z
  have idx : ∃ I, t.T.M₁.Indexed A.P.ω Y I := by
    by_cases ne : ∃ x, M.mem x Y
    · obtain ⟨x,b⟩ := ne
      obtain ⟨I,f,o⟩ := Cuts.pad A.P.z b (show M.MemberSubset Y Y from fun _ => id) m
      have cl := (t.T.A.both_closed t.T.D t.T.wk t.T.closed).1
      have inn := cl I (sequence f).1 fun _ z _ v => sub _ (k _ ((sequence f).2 _ z _ v))
      have l := t.T.M₁.range_mem (Y := Y) inn (fun _ =>
        ⟨fun y => (o _ y).imp fun _ a => a.2,fun ⟨_,a⟩ => (f.bound_l a).2⟩)
      exact ⟨I,l,inn,fun i j _ _ y z =>
        f.2.2 _ j _ (f.bound_l y).2 _ (f.bound_l z).2 y z,o⟩
    have m := t.T.M₁.finite A.P.hw
      (ZF.finite_empty_l (pairing A.P.z) (ZFC.models_zf_l A.P.z) A.P.hw
        (fun _ y => ne ⟨_,y⟩)) (fun _ y => sub _ (k _ y))
    exact ⟨Y,m,m,fun _ _ _ _ ⟨_,_,y⟩ => (ne ⟨_,y⟩).elim,fun _ y => (ne ⟨_,y⟩).elim⟩
  obtain ⟨I,i⟩ := idx
  exact ⟨Y,β,F,small,k,g,i.set,q,h.indexed_relation t.T.wk q i e,u⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
