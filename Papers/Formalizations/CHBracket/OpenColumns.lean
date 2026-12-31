import Formalizations.CHBracket.OpenReflection
import Formalizations.CHBracket.MixedClauses

/-!
# Reading all columns of one name in the independent product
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
open Cuts.Reading
variable {W₀ F₀ : M.Domain}
variable {J₀ : A.N.Domain} (cl : t.Closed)
    (g : P.Columns H Y D) (ref : Refines_d (S := A.N) (A.e A.length) P.Q (A.e t.T.first.R) Z (A.e Y))

include g in
theorem recovered (i p) (h : A.N.mem i (A.e A.length)) (l : A.N.mem p P.Q) :
    Cell_d (S := A.N) (A.e (t.T.A.j D).val) (A.e A.length) i i p ↔ Rd_entry_d i p (A.e Y) := by
  obtain ⟨x,u,rfl⟩ := (A.map.full _ _).mp h
  obtain ⟨y,w,rfl⟩ := (P.tail _).mp l
  exact A.cell_iff.symm.trans ((g.1 _ _ u (P.L.one.has w)).trans A.entry_iff)

include ref in
theorem rectangle (m : M.mem r A.length)
    (f : ∀ p, t.T.first.Has p → (M.mem p X ↔ Rd_entry_d r p Y))
    (q : Cuts.Reading.Rectangle_d (S := A.N) P.Q (A.e t.T.first.R) Z (A.e r) (A.e s) U) :
    P.Over X U s := by
  intro p k i
  obtain ⟨x,l,rfl⟩ := (P.tail _).mp k
  have j := A.entry_iff.mp ((f _ (P.L.one.has l)).mp (A.mem_iff.mp i))
  exact q _ k ((ref _ (A.mem_iff.mpr m) _ k).1 j)

def OpenColumns (H Z L : A.N.Domain) :=
  Cuts.Reading.Reflect_d (pairing A.map.zfc) (A.e A.length) (A.e d) c (A.e t.T.W.D)
    P.Q (A.e t.T.first.R) L Z (A.e t.table.first) ∧
  ∀ r, M.mem r A.length → ∃ X B, A.N.MemberSubset B (A.e A.length) ∧
    (∀ i, A.N.mem i (A.e A.length) → (A.N.mem i B ↔ Rd_entry_d i (A.e r) L)) ∧
    (∀ s U, Cuts.Reading.Rectangle_d (S := A.N) P.Q (A.e t.T.first.R) Z (A.e r) (A.e s) U →
      P.Over X U s) ∧
    ∀ K U, A.N.MemberSubset K (A.e d) → Independent.Join_d (S := A.N) P.B P.V H K U →
      ∃ E, M.MemberSubset E d ∧ A.e E = K ∧ P.Effective B X E U

include cl g ref in
theorem open_columns : ∃ L, P.OpenColumns H Z L := by
  obtain ⟨L,l⟩ := marking A.map.zfc (A.e A.length) P.G (A.e D.val)
  have s := (t.large_sets cl).1
  refine ⟨L,Cuts.Reading.reflect P.sq.factors A.regular.1.1.transitive
    (fun _ y => (s _ y).1) ref (P.recovered g) l g.2.1,fun r m => ?_⟩
  obtain ⟨X,B,_,f,u,w,v⟩ := g.2.2 _ m
  exact ⟨X,B,u,fun _ h => (w _ h).trans (l _ h _ (A.mem_iff.mpr m)).symm,
    fun _ _ => P.rectangle ref m f,v⟩

include cl in
theorem label_open (h : P.Graph H)
    (b : Basic_d (S := A.N) (A.e A.length) P.Q Z) (v : A.SmallFamily Z) :
    ∃ L, P.OpenColumns H Z L := by
  obtain ⟨Y,y,d⟩ := P.generators cl b v
  obtain ⟨X,x⟩ := P.columns cl h y
  exact P.open_columns cl x d

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
