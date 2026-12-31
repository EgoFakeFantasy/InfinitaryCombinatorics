import Formalizations.CHBracket.ClauseActual
import Formalizations.CHBracket.MixedReflection
import Formalizations.CHBracket.ClauseIndex

/-!
# Reflecting simultaneous, newly selected disjunctions about the actual coloring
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
variable {f : t.T.M₀.X.Domain} (n : M.mem N A.length) (hb : M.mem β A.length)
  (u : Reads (t := t) Z N β f)
  (lo : Index_d (S := M) A.length t.T.ground.B t.T.ground.R N d β f.val X'.val
    t.table.A.val D.val)
  (hi : Index_d (S := M) t.T.κ₁ t.T.first.B t.T.first.R N d β (t.T.A.j f).val
    (t.T.A.j X').val t.table.first (t.T.A.j D).val)

include n hb u hi in
theorem dense_clauses (s : A.N.MemberSubset H (A.e N))
    (a : Requires_d (S := A.N) P.Q (A.e t.T.first.R) Z (A.e N) (A.e d)
      (A.e (t.T.A.j X').val) (A.e t.table.first) (A.e A.length) H p) :
    DenseRows_d (S := A.N) P.Q (A.e t.T.first.R) (A.e (t.T.A.j D).val) (A.e A.length) H p := by
  intro r h q k e
  obtain ⟨r',z,rfl⟩ := (A.map.full _ _).mp (s r h)
  obtain ⟨x,l,j,m⟩ := a _ h _ k e
  obtain ⟨x',v,rfl⟩ := (P.tail _).mp l
  obtain ⟨y,g,o,c'⟩ := P.refine_option n hb u hi z v m
  obtain ⟨w,k',rfl⟩ := (P.tail _).mp k
  have yy := P.L.one.has g
  have le := t.T.first.trans yy (P.L.one.has v) (P.L.one.has k') o (A.entry_iff.mpr j)
  exact ⟨_,P.tail.read.mpr g,A.entry_iff.mp le,_,P.tail.read.mpr g,
    A.entry_iff.mp (t.T.first.refl yy),A.cell_iff.mp c'⟩

theorem clauses_ranked (X : t.T.M₀.X.Domain) (closed : t.Ranked) :
    ClauseReflection_d (pairing A.map.zfc) (A.e A.length) (A.e d) c (A.e t.T.W.D)
      P.G P.Q (A.e t.T.first.R) (A.e X.val) (A.e (t.T.A.j X).val) (A.e t.table.first) := by
  intro I m H Z s L l p k v
  obtain ⟨N,n,rfl⟩ := (A.map.full _ _).mp m
  obtain ⟨β,b,f,u⟩ := P.read_options_ranked closed n Z
  obtain ⟨D,lo,hi⟩ := t.T.index_both t.table X n b f
  have a : A.SmallFamily H := le_comp (ZFC.models_zf_l A.map.zfc)
    (ZF.exists_inclusionInjection (ZFC.models_zf_l A.map.zfc) (pairing A.map.zfc) s) (A.collapsed m)
  have y : A.N.MemberSubset H (A.e A.length) :=
    fun i j => A.regular.1.1.transitive _ m _ (s i j)
  obtain ⟨i,w,e⟩ := P.reflects_ranked D closed H L y a l p k (P.dense_clauses n b u hi s v)
  obtain ⟨j,o,rfl⟩ := (A.map.full _ _).mp (t.measure_values L l i w)
  exact ⟨_,w,P.result n u lo s o e⟩

theorem clauses (X : t.T.M₀.X.Domain) (closed : t.Closed) :
    ClauseReflection_d (pairing A.map.zfc) (A.e A.length) (A.e d) c (A.e t.T.W.D)
      P.G P.Q (A.e t.T.first.R) (A.e X.val) (A.e (t.T.A.j X).val) (A.e t.table.first) :=
  P.clauses_ranked X closed.ranked

theorem vertex (X : t.T.M₀.X.Domain) (closed : t.Closed)
    {I U B : A.N.Domain} (m : A.N.mem I (A.e A.length))
    (s : A.N.MemberSubset H I)
    (l : A.N.MemberSubset U (A.e t.T.W.D)) (a : A.SmallFamily U)
    (i : A.N.MemberSubset B (A.e A.length)) (j : A.SmallFamily B)
    (k : A.N.mem p P.Q)
    (v : Requires_d (S := A.N) P.Q (A.e t.T.first.R) Z I (A.e d)
      (A.e (t.T.A.j X).val) (A.e t.table.first) (A.e A.length) H p) :
    ∃ y, A.N.mem y (A.e A.length) ∧ (∀ Y, A.N.mem Y U → A.N.mem y Y) ∧
      (∀ x, A.N.mem x B → A.N.mem x y) ∧
      Succeeds_d (pairing A.map.zfc) P.G Z I (A.e d) (A.e X.val) c y H := by
  obtain ⟨L,w,e,b⟩ := (t.large_sets closed).2 _ _ l i a j
  obtain ⟨y,t',h⟩ := P.clauses X closed _ m H Z s L w p k v
  exact ⟨y,((t.large_sets closed).1 L w).1 y t',fun _ u => e _ u y t',fun _ z => b _ z y t',h⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
