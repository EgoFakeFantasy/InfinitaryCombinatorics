import Formalizations.CHBracket.LabelColumns
import Formalizations.CHBracket.LabelSeed
import Formalizations.CHBracket.ClauseReflection

/-!
# Transfer and reflection of the same family of basic tests

The family can be any relation in the first ultrapower. Below the
seed, the construction uses the actual coloring and the original
generic. The allowed alternatives can be chosen later, in the
extension, with the earlier vertices and the root parameters.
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

def Columns (H : A.N.Domain) (Y : M.Domain) (X : t.T.M₀.X.Domain) :=
  Family (t := t) Y X ∧
  ClauseReflection_d (pairing A.map.zfc) (A.e A.length) (A.e d) c (A.e t.T.W.D)
    P.G P.Q (A.e t.T.first.R) (A.e X.val) (A.e (t.T.A.j X).val) (A.e t.table.first) ∧
  ∀ r, M.mem r A.length → ∃ R B, M.mem R t.T.A.U ∧
    (∀ p, t.T.first.Has p → (M.mem p R ↔ Rd_entry_d r p Y)) ∧
    A.N.MemberSubset B (A.e A.length) ∧
    (∀ i, A.N.mem i (A.e A.length) →
      (A.N.mem i B ↔ LabelAt_d (S := A.N) P.G (A.e X.val) i (A.e r))) ∧
    ∀ K U, A.N.MemberSubset K (A.e d) → Independent.Join_d (S := A.N) P.B P.V H K U →
      ∃ E, M.MemberSubset E d ∧ A.e E = K ∧ P.Effective B R E U

theorem columns_ranked (closed : t.Ranked) (g : P.Graph H) (v : M.mem Y t.T.A.U) :
    ∃ X, P.Columns H Y X := by
  obtain ⟨X,h⟩ := t.T.labels v
  have f : Family (t := t) Y X := fun r p m u => h _ _ m (t.T.first.small u)
  refine ⟨X,f,P.clauses_ranked X closed,fun r m => ?_⟩
  obtain ⟨R,B,k,w,l,s,a⟩ := P.column X f m v
  exact ⟨R,B,k,w,s,a,fun _ _ => P.effective g l⟩

theorem columns (closed : t.Closed) (g : P.Graph H) (v : M.mem Y t.T.A.U) :
    ∃ X, P.Columns H Y X :=
  P.columns_ranked closed.ranked g v

theorem all_clauses (closed : t.Closed) :
    ∃ H, P.Transfers H ∧ ∀ Y, M.mem Y t.T.A.U → ∃ X, P.Columns H Y X := by
  obtain ⟨H,g⟩ := P.transfers
  exact ⟨H,g,fun _ => P.columns closed g.1.1⟩

end Product
end Setup

def Clauses :=
  ∀ d, A.N.mem d (A.e A.P.ω) → (∃ a, A.N.mem a d) →
    ∀ c, Paint_d (pairing A.map.zfc) d (A.e A.length) c →
      ∀ X, Light_d (pairing A.P.z) A.length X →
        ∃ e, A.e e = d ∧ ∃ t : A.Setup e c, M.mem X t.T.W.U ∧ t.Closed ∧
          ∃ P : t.Product, ∃ H, P.Transfers H ∧
            ∀ Y, M.mem Y t.T.A.U → ∃ X, P.Columns H Y X

theorem clauses (h : A.Strong) : A.Clauses := by
  intro d i a c p _ l
  obtain ⟨e,r,t,x,z⟩ := A.closed_setup h i a p l
  obtain ⟨P⟩ := t.product
  exact ⟨e,r,t,x,z,P,P.all_clauses z⟩

end Mixed

theorem consistent_clauses (h : Consistent strongTheory) :
    ∃ (M : Structure.{1}) (A : Mixed M), M.Models strongTheory ∧
      GenericExtension M A.N ∧ A.N.Models common ∧ A.Strong ∧ A.Clauses := by
  obtain ⟨M,A,n,e,c,s,_⟩ := consistent_measure h
  exact ⟨M,A,n,e,c,s,A.clauses s⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
