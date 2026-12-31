import Formalizations.CHBracket.QuotientInside
import Formalizations.CHBracket.QuotientRectangle

/-!
# Coding quotient Boolean values by Separation

The trace is a regular open subset of the independent square.
It is computed using the synchronized dense suborder in the
extension, and agrees pointwise with the external density test.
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

set_predicate QuotientAt_d / quotientAt_m (V Y X p) in S :=
  ⟪∀ z ∈ Y, rd_entry0_sat_l(z,p,V) →
    ∃ u ∈ Y, rd_entry0_sat_l(u,z,V) ∧ u ∈ X⟫

set_predicate QTrace_d / qTrace_m (B V Y X U) in S :=
  ⟪∀ p, p ∈ U ↔ p ∈ B ∧ quotientAt_sat_l(V,Y,X,p)⟫

include Z in
theoremₛ trace (B V Y X : S.Domain) : ∃ U, QTrace_d (S := S) B V Y X U := by
  obtainₛ U, t := ⟪p ∈ B | quotientAt_sat_l(V,Y,X,p)⟫
  exact ⟨U,t⟩

include Z in
theorem trace_unique {U W} (h : QTrace_d (S := S) B V Y X U)
    (k : QTrace_d (S := S) B V Y X W) : U = W :=
  Z.1.eq_of_same_members _ _ fun p => (h p).trans (k p).symm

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

abbrev Trace (X : M.Domain) (V : A.N.Domain) := QTrace_d (S := A.N) P.B P.V P.Y (A.e X) V

theorem trace (X) : ∃ U, P.Trace X U := Independent.trace A.map.zfc _ _ _ _

theorem trace_iff (h : P.Trace X U) (m : A.N.mem p P.B) (k : KPair_d A.N p (A.e r) (A.e s)) :
    A.N.mem p U ↔ P.L.Below t.G r s X := by
  rw [h p,and_iff_right m]
  constructor
  · intro d z x y g n l v
    have b := P.synced g
    obtain ⟨w,e,f,a⟩ := d _ (P.sync.read.mpr g) ((P.le b m (A.pair_iff.mp n) k).mpr ⟨l,v⟩)
    obtain ⟨u,i,rfl⟩ := (P.sync _).mp e
    have u' := P.L.two.has i
    obtain ⟨a',b',c',_⟩ := (t.C.car _).mp u'
    exact ⟨u,i,(t.C.order u' (P.L.two.has g) c' n).mpr
      ((P.le (P.synced i) b (A.pair_iff.mp c') (A.pair_iff.mp n)).mp f),A.mem_iff.mp a⟩
  intro d z g l
  obtain ⟨u,i,rfl⟩ := (P.sync _).mp g
  have u' := P.L.two.has i
  obtain ⟨x,y,n,_⟩ := (t.C.car _).mp u'
  obtain ⟨v,w⟩ := (P.le (P.synced i) m (A.pair_iff.mp n) k).mp l
  obtain ⟨e,a,b,c⟩ := d u x y i n v w
  have m' := P.L.two.has a
  obtain ⟨a',b',c',_⟩ := (t.C.car _).mp m'
  exact ⟨_,P.sync.read.mpr a,(P.le (P.synced a) (P.synced i) (A.pair_iff.mp c') (A.pair_iff.mp n)).mpr
    ((t.C.order m' u' c' n).mp b),A.mem_iff.mpr c⟩

theorem regular (h : P.Trace X U) : Open_d (S := A.N) P.B P.V U := by
  refine ⟨fun _ m => ((h _).mp m).1,?_,?_⟩
  · intro p m q n e
    obtain ⟨k,d⟩ := (h _).mp m
    refine (h _).mpr ⟨n,?_⟩
    intro z g l
    obtain ⟨x,t',rfl⟩ := (P.sync _).mp g
    exact d _ g (P.order.2.1 _ (P.synced t') _ n _ k l e)
  intro p m d
  refine (h _).mpr ⟨m,?_⟩
  intro z g l
  obtain ⟨x,t',rfl⟩ := (P.sync _).mp g
  obtain ⟨q,n,e,k⟩ := d _ (P.synced t') l
  obtain ⟨v,y,u,o⟩ := P.dense n
  obtain ⟨w,a,b,c⟩ := ((h _).mp k).2 _ y o
  obtain ⟨z,s,rfl⟩ := (P.sync _).mp a
  exact ⟨_,a,P.order.2.1 _ (P.synced s) _ u _ (P.synced t') b
    (P.order.2.1 _ u _ n _ (P.synced t') o e),c⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
