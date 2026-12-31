import Formalizations.CHBracket.TransferActual
import Formalizations.CHBracket.MixedQuotient

/-!
# Transfer in arbitrary mixed extensions, including nonstandard finite systems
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

def Effective (B : A.N.Domain) (Y K : M.Domain) (U : A.N.Domain) :=
  (∀ b N E I D Z, t.C.Pattern b N E I D Z → t.G b →
    (∀ x s, M.mem x Z → Rd_entry_d x s D → P.Over Y U s) →
    ∃ L, M.mem L t.T.W.D ∧ M.MemberSubset L A.length ∧
      ∀ i, M.mem i L → A.N.mem (A.e i) B →
        Returned t.T t.table t.G K N E I D Z i) ∧
  ∀ s, A.N.mem (A.e s) P.Q → P.Over Y U s →
    ∃ L, M.mem L t.T.W.D ∧ M.MemberSubset L A.length ∧
      ∀ i, M.mem i L → A.N.mem (A.e i) B →
        ∃ p, A.N.mem (A.e p) P.Q ∧ Rd_entry_d (A.e p) (A.e s) (A.e t.T.first.R) ∧
          Shade_d (S := M) t.T.first.B t.T.first.R t.table.first i A.length K p

theorem effective (g : P.Graph H) (l : Label (t := t) Y B)
    {K} (s : A.N.MemberSubset K (A.e d)) (j : Join_d (S := A.N) P.B P.V H K U) :
    ∃ E, M.MemberSubset E d ∧ A.e E = K ∧ P.Effective B Y E U := by
  obtain ⟨E,_,_,V,k,e,_,_,_,sum,u,i⟩ := P.all_joins g s
  obtain rfl : V = U := A.map.zfc.1.eq_of_same_members _ _ fun p => (i p).trans (j p).symm
  exact ⟨E,k,e,fun _ _ _ _ _ _ => P.pattern l k sum u,
    fun _ v => P.one l k sum u (P.tail.read.mp v)⟩

def Transfers (H : A.N.Domain) :=
  P.Complete H ∧ ∀ Y, M.mem Y t.T.A.U → ∃ B, Label (t := t) Y B ∧
    ∀ K U, A.N.MemberSubset K (A.e d) → Join_d (S := A.N) P.B P.V H K U →
      ∃ E, M.MemberSubset E d ∧ A.e E = K ∧ P.Effective B Y E U

theorem transfers : ∃ H, P.Transfers H := by
  obtain ⟨H,h⟩ := P.complete
  refine ⟨H,h,fun _ m => ?_⟩
  obtain ⟨B,b⟩ := P.label m
  exact ⟨B,b,fun _ _ => P.effective h.1 b⟩

end Product
end Setup

def Transfer :=
  ∀ d, A.N.mem d (A.e A.P.ω) → (∃ a, A.N.mem a d) →
    ∀ c, Paint_d (pairing A.map.zfc) d (A.e A.length) c →
      ∃ e, A.e e = d ∧ ∃ t : A.Setup e c, ∃ P : t.Product, ∃ H, P.Transfers H

theorem transfer : A.Transfer := by
  intro d i a c p
  obtain ⟨e,r,⟨t⟩⟩ := A.setup i a p
  obtain ⟨P⟩ := t.product
  exact ⟨e,r,t,P,P.transfers⟩

end Mixed

theorem consistent_transfer (h : Consistent strongTheory) :
    ∃ (M : Structure.{1}) (A : Mixed M), M.Models strongTheory ∧ M.Models preparedTheory ∧
      GenericExtension M A.N ∧ A.N.Models common ∧ A.Transfer := by
  obtain ⟨M,A,s,t,e,r⟩ := consistent_continuum h
  exact ⟨M,A,s,t,e,r,A.transfer⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
