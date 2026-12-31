import Formalizations.CHBracket.ShortTrace
import Formalizations.CHBracket.QuotientInside

/-!
# Reading small parameters using fixed root codes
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

include P in
theorem bound_reading (s : SmallSet_d (pairing A.P.z) A.length X) (F : M.Domain) :
    ∃ β, M.mem β A.length ∧ ∀ i, M.mem i X → (∃ q, t.G q ∧ Rd_entry_d i q F) →
      ∃ q, M.mem q β ∧ t.G q ∧ Rd_entry_d i q F := by
  have b : A.N.MemberSubset P.G (A.e A.length) := by
    intro a m
    obtain ⟨p,k,rfl⟩ := (P.filter _).mp m
    exact A.mem_iff.mpr (t.T.ground.small (t.gen.proper p k).1)
  have l := A.ready.2.1
  obtain ⟨R,f,u⟩ := select_witness A.map.zfc ⟨_,A.mem_iff.mpr (A.P.omega_lt l)⟩ b (A.e X) (A.e F)
  obtain ⟨H,sH,⟨α,m,a⟩,v⟩ := A.P.cover l A.last (A.P.unrestricted l A.last).2.1 A.gen A.map s f
  obtain ⟨β,k,o⟩ := regular_cut A.P.z l.2.1 m sH a
  refine ⟨β,k,fun i n e => ?_⟩
  obtain ⟨p,g,r⟩ := e
  obtain ⟨y,_,h⟩ := f.2.2 _ (A.mem_iff.mpr n)
  obtain ⟨q,c,rfl⟩ := (A.map.full H y).mp (v _ _ h)
  obtain ⟨d,w⟩ := u _ _ h ⟨_,P.filter.read.mpr g,A.entry_iff.mp r⟩
  exact ⟨_,o q c,P.filter.read.mp d,A.entry_iff.mpr w⟩

theorem reading (X : M.Domain) (B : A.N.Domain) :
    ∃ R, ∀ i, M.mem i X → (A.N.mem (A.e i) B ↔ ∃ p, t.G p ∧ Rd_entry_d i p R) := by
  obtain ⟨s,_,v⟩ := value_name_l B
  obtain ⟨C,c⟩ := KP.kprod_exists_l A.ground_kp A.D X
  obtain ⟨U,_,e⟩ := trace_exists A.P.z c A.D A.V A.P.b s
  have o := (A.P.stable A.last).1.order
  obtain ⟨R,r⟩ := compose_trace A.P.z X t.T.ground.B A.D t.F U
  refine ⟨R,fun i k => ?_⟩
  refine (trace_truth A.P.z o A.gen (A.P.base A.last A.gen) (fun p h =>
    ⟨p,below_refl_l o h (fun x => KP.mem_irrefl_d A.ground_kp _ (x ▸ h)),h⟩)
    e A.e A.map.checks v k).trans ?_
  constructor
  · rintro ⟨p,g,h,j⟩
    obtain ⟨a,m,u⟩ := t.repr.fn.2.2 _ h
    exact ⟨a,⟨p,g,u⟩,(r.2 _ _).mpr ⟨k,m,p,h,u,j⟩⟩
  rintro ⟨p,g,j⟩
  obtain ⟨_,_,a,h,u,l⟩ := (r.2 _ _).mp j
  exact ⟨a,(t.repr.reflects (z := A.P.z) A.gen u).mp g,h,l⟩

include P in
theorem short_reading (s : SmallSet_d (pairing A.P.z) A.length X) (B : A.N.Domain) :
    ∃ β R, M.mem β A.length ∧
      (∀ z, M.mem z R → ∃ a, M.mem a X ∧ ∃ b, M.mem b β ∧ KPair_d M z a b) ∧
      ∀ i, M.mem i X →
        (A.N.mem (A.e i) B ↔ ∃ p, M.mem p β ∧ t.G p ∧ Rd_entry_d i p R) := by
  obtain ⟨F,h⟩ := reading (t := t) X B
  obtain ⟨β,b,u⟩ := P.bound_reading s F
  obtain ⟨R,r⟩ := trim_trace A.P.z X β F
  refine ⟨β,R,b,r.1,fun i m => (h i m).trans ⟨fun y => ?_,?_⟩⟩
  · obtain ⟨p,l,g,e⟩ := u i m y
    exact ⟨p,l,g,(r.2 _ _).mpr ⟨m,l,e⟩⟩
  exact fun ⟨p,_,g,k⟩ => ⟨p,g,((r.2 _ _).mp k).2.2⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
