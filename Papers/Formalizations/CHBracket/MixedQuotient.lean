import Formalizations.CHBracket.QuotientActual
import Formalizations.CHBracket.QuotientUniform

/-!
# Quotient comparison for a family in the given extension

Each colour set of the extension has a join in the internal product.
Whenever it covers a family of ground rectangles in the product of
the two tail quotients, one root condition works for all corresponding
ground comparisons.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}

namespace Independent
variable {Q R B V X Y H a b c p q r s x y u v : S.Domain}

set_predicate Rectangles_d / rectangles_m (Q B X Y U) in S :=
  ⟪∀ x ∈ Q, x ∈ X → ∀ y ∈ Q, y ∈ Y → ∀ p ∈ B, kpair0_sat_l(p,x,y) → p ∈ U⟫

end Independent
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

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

theorem rectangles (v : P.Trace z V) :
    Rectangles_d (S := A.N) P.Q P.B (A.e X) (A.e Y) V ↔ P.L.Rectangles t.G X Y z := by
  constructor
  · intro h r s i j l n
    obtain ⟨p,k,m⟩ := P.pair l n
    exact (P.trace_iff v k m).mp (h _ (P.tail.read.mpr l) (A.mem_iff.mpr i)
      _ (P.tail.read.mpr n) (A.mem_iff.mpr j) _ k m)
  intro h x l i y n j p k w
  obtain ⟨r,a,rfl⟩ := (P.tail _).mp l
  obtain ⟨s,b,rfl⟩ := (P.tail _).mp n
  exact (P.trace_iff v k w).mpr (h _ _ (A.mem_iff.mp i) (A.mem_iff.mp j) a b)

theorem comparison (v : P.Trace z V) (o : t.C.source.Open z) :
    Rectangles_d (S := A.N) P.Q P.B (A.e X) (A.e Y) V ↔
      ∃ g, t.G g ∧ ∀ e, M.mem e t.C.D → Lifted.Tables.Rectangle t.T X Y e →
        BelowRoot_d (S := M) t.T.ground.R P.L.Y e g → M.mem e z :=
  (P.rectangles v).trans (P.L.test t.gen o)

def Complete (H : A.N.Domain) :=
  P.Graph H ∧ Poset_d (S := A.N) P.B P.V ∧
  Independent.Partition_d (S := A.N) (A.e d) P.B P.V H ∧
  ∀ K, A.N.MemberSubset K (A.e d) → ∃ E U Z V, M.MemberSubset E d ∧ A.e E = K ∧
    M.mem U t.T.D.U ∧ t.C.Band t.table E U ∧ t.π.Maps U Z ∧ t.C.source.Sum t.H E Z ∧
    P.Trace Z V ∧ Independent.Join_d (S := A.N) P.B P.V H K V ∧
    ∀ X Y, Rectangles_d (S := A.N) P.Q P.B (A.e X) (A.e Y) V ↔
      ∃ g, t.G g ∧ ∀ e, M.mem e t.C.D → Lifted.Tables.Rectangle t.T X Y e →
        BelowRoot_d (S := M) t.T.ground.R P.L.Y e g → M.mem e Z

theorem complete : ∃ H, P.Complete H := by
  obtain ⟨H,g⟩ := P.graph
  refine ⟨H,g,P.order,P.partition g,fun _ s => ?_⟩
  obtain ⟨E,U,Z,V,k,e,m,b,f,l,v,i⟩ := P.all_joins g s
  exact ⟨E,U,Z,V,k,e,m,b,f,l,v,i,fun _ _ => P.comparison v (t.π.range f)⟩

end Product

theorem quotient : ∃ P : t.Product, ∃ H, P.Complete H := by
  obtain ⟨P⟩ := t.product
  exact ⟨P,P.complete⟩

end Setup

def Quotients :=
  ∀ d, A.N.mem d (A.e A.P.ω) → (∃ a, A.N.mem a d) →
    ∀ c, Paint_d (pairing A.map.zfc) d (A.e A.length) c →
      ∃ e, A.e e = d ∧ ∃ t : A.Setup e c, ∃ P : t.Product, ∃ H, P.Complete H

theorem quotients : A.Quotients := by
  intro d i a c p
  obtain ⟨e,r,⟨t⟩⟩ := A.setup i a p
  exact ⟨e,r,t,t.quotient⟩

end Mixed

theorem consistent_quotients (h : Consistent strongTheory) :
    ∃ (M : Structure.{1}) (A : Mixed M), M.Models strongTheory ∧ M.Models preparedTheory ∧
      GenericExtension M A.N ∧ A.N.Models common ∧ A.Quotients := by
  obtain ⟨M,A,s,t,e,r⟩ := consistent_continuum h
  exact ⟨M,A,s,t,e,r,A.quotients⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
