import Formalizations.CHBracket.TransferLabels
import Formalizations.CHBracket.QuotientTrace
import Formalizations.CHBracket.TransferSingle

/-!
# Finite constraints for the independent square in the extension

Inputs use the surviving square and its genuine Boolean joins. The
membership set of vertices may belong to the extension.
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
open Lifted.Tables.Pattern
variable {N E I D Z K F : M.Domain}

def Over (Y : M.Domain) (U : A.N.Domain) (s : M.Domain) :=
  ∀ p, A.N.mem p P.Q → A.N.mem p (A.e Y) →
    ∀ q, KPair_d A.N q p (A.e s) → A.N.mem q U

theorem test (u : P.Trace F U) (o : P.Over Y U s)
    (v : P.L.Tail t.G r) (m : M.mem r Y) (l : P.L.Tail t.G s) :
    P.L.Below t.G r s F := by
  obtain ⟨p,a,k⟩ := P.pair v l
  exact (P.trace_iff u a k).mp (o _ (P.tail.read.mpr v) (A.mem_iff.mpr m) _ k)

def Label (Y : M.Domain) (B : A.N.Domain) :=
  ∃ X : t.T.M₀.X.Domain,
    (∀ p, t.T.first.Has p → (Rd_entry_d A.length p (t.T.A.j X).val ↔ M.mem p Y)) ∧
    A.Represents B (fun i => ∃ q, t.G q ∧ Rd_entry_d i q X.val)

include P in
theorem label (m : M.mem Y t.T.A.U) : ∃ B, Label (t := t) Y B := by
  obtain ⟨X,h⟩ := t.T.A.seed_label m
  obtain ⟨B,b⟩ := P.filter.preimage X.val
  refine ⟨B,X,fun _ k => h _ (t.T.first.small k),fun i => (b i).trans ?_⟩
  exact exists_congr fun x => and_congr_left fun _ => exists_congr fun _ => and_comm

variable (l : Label (t := t) Y B)
    (sK : M.MemberSubset K d) (sum : t.C.source.Sum t.H K F) (u : P.Trace F U)

include l sK sum u

theorem pattern (pat : t.C.Pattern b N E I D Z) (g : t.G b)
    (o : ∀ x s, M.mem x Z → Rd_entry_d x s D → P.Over Y U s) :
    ∃ L, M.mem L t.T.W.D ∧ M.MemberSubset L A.length ∧
      ∀ i, M.mem i L → A.N.mem (A.e i) B →
        Returned t.T t.table t.G K N E I D Z i := by
  obtain ⟨X,v,m⟩ := l
  obtain ⟨L,k,n,h⟩ := pat.all_nodes t.table sK X P.L t.gen t.handles.1 sum g (by
    intro p x s a r j e
    exact P.test u (o _ _ j e) a ((v _ (P.L.one.has a)).mp r)
      ((P.L.tail_iff (pat.nodes.bound_l e).2 (pat.root _ _ e)).mpr g))
  exact ⟨L,k,n,fun i a j => h i a (m.read.mp j)⟩

theorem one (v : P.L.Tail t.G s) (o : P.Over Y U s) :
    ∃ L, M.mem L t.T.W.D ∧ M.MemberSubset L A.length ∧
      ∀ i, M.mem i L → A.N.mem (A.e i) B →
        ∃ p, A.N.mem (A.e p) P.Q ∧ Rd_entry_d (A.e p) (A.e s) (A.e t.T.first.R) ∧
          Shade_d (S := M) t.T.first.B t.T.first.R t.table.first i A.length K p := by
  obtain ⟨X,h,m⟩ := l
  obtain ⟨L,k,n,e⟩ := single t.table sK X P.L t.gen t.handles.1 sum v
    (fun p a r => P.test u o a ((h _ (P.L.one.has a)).mp r) v)
  refine ⟨L,k,n,fun i a b => ?_⟩
  obtain ⟨p,x,y,z⟩ := e i a (m.read.mp b)
  exact ⟨p,P.tail.read.mpr x,A.entry_iff.mp y,z⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
