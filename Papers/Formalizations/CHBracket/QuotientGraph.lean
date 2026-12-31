import Formalizations.CHBracket.QuotientTrace
import Formalizations.CHBracket.QuotientPartition

/-!
# A set in the extension indexing all quotient pieces

The index set is the check image of the internal palette. Replacement
applied to the trace operation produces the graph of the partition.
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

def Graph (H : A.N.Domain) :=
  ∀ a V, Rd_entry_d a V H ↔ A.N.mem a (A.e d) ∧
    ∃ X, Rd_entry_d a X (A.e t.H) ∧ Independent.QTrace_d (S := A.N) P.B P.V P.Y X V

theorem graph : ∃ H, P.Graph H := by
  let D := A.e d
  let F := A.e t.H
  let B := P.B
  let V := P.V
  let Y := P.Y
  have Z := ZFC.models_zf_l A.map.zfc
  let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ Z',_h,H,_fn,g := ⟪a ∈ D ↦ W | ∃ X,
    rd_entry0_sat_l(a,X,F) ∧ qTrace_sat_l(B,V,Y,X,W)⟫ using I
  case total =>
    intro a m
    obtain ⟨x,k,rfl⟩ := (A.map.full _ _).mp m
    obtain ⟨U,u⟩ := t.partition.total x k
    obtain ⟨W,h⟩ := P.trace U
    exact ⟨W,A.e U,A.entry_iff.mp u,h⟩
  case unique =>
    rintro a _ U V ⟨X,b,h⟩ ⟨Y,l,k⟩
    obtain ⟨r,x,o,rfl,rfl⟩ := image_entry_pull_l A.ground_kp A.map.zfc.1 A.e A.map.inj A.map.full b
    obtain ⟨s,y,q,e,rfl⟩ := image_entry_pull_l A.ground_kp A.map.zfc.1 A.e A.map.inj A.map.full l
    obtain rfl := A.map.inj e
    obtain rfl := t.partition.unique _ _ _ o q
    exact trace_unique A.map.zfc h k
  exact ⟨H,g⟩

variable (g : P.Graph H)
include g

theorem read (h : Rd_entry_d p U H) :
    ∃ a X, M.mem a d ∧ A.e a = p ∧ Rd_entry_d a X t.H ∧ P.Trace X U := by
  obtain ⟨m,V,i,l⟩ := (g _ _).mp h
  obtain ⟨a,X,o,rfl,rfl⟩ := image_entry_pull_l A.ground_kp A.map.zfc.1 A.e A.map.inj A.map.full i
  exact ⟨a,X,A.mem_iff.mp m,rfl,o,l⟩

theorem member (h : Rd_entry_d a X t.H) (k : P.Trace X U) : Rd_entry_d (A.e a) U H :=
  (g _ _).mpr ⟨A.mem_iff.mpr (t.partition.values _ _ h).1,A.e X,A.entry_iff.mp h,k⟩

theorem total (h : A.N.mem p (A.e d)) : ∃ U, Rd_entry_d p U H := by
  obtain ⟨a,i,rfl⟩ := (A.map.full _ _).mp h
  obtain ⟨X,r⟩ := t.partition.total a i
  obtain ⟨U,k⟩ := P.trace X
  exact ⟨U,P.member g r k⟩

theorem unique (h : Rd_entry_d p U H) (k : Rd_entry_d p V H) : U = V := by
  obtain ⟨a,X,_,rfl,r,u⟩ := P.read g h
  obtain ⟨b,Y,_,e,s,v⟩ := P.read g k
  obtain rfl := A.map.inj e
  obtain rfl := t.partition.unique _ _ _ r s
  exact trace_unique A.map.zfc u v

theorem value (h : Rd_entry_d p U H) : A.N.mem p (A.e d) ∧ Open_d (S := A.N) P.B P.V U := by
  obtain ⟨_,_,m,rfl,_,k⟩ := P.read g h
  exact ⟨A.mem_iff.mpr m,P.regular k⟩

theorem piece (h : A.N.mem p P.B) (k : KPair_d A.N p (A.e r) (A.e s)) :
    (∃ V, Rd_entry_d (A.e a) V H ∧ A.N.mem p V) ↔ P.L.Piece t.G t.H a r s := by
  constructor
  · rintro ⟨V,l,m⟩
    obtain ⟨b,X,_,e,o,u⟩ := P.read g l
    obtain rfl := A.map.inj e
    exact ⟨X,o,(P.trace_iff u h k).mp m⟩
  rintro ⟨X,u,m⟩
  obtain ⟨V,v⟩ := P.trace X
  exact ⟨V,P.member g u v,(P.trace_iff v h k).mpr m⟩

end Product
end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
