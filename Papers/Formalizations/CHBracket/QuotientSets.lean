import Formalizations.CHBracket.MixedModels
import Formalizations.CHBracket.ColorGeneric
import Formalizations.CHBracket.QuotientRoot

/-!
# Presenting the surviving conditions by sets in the actual extension

All elements of a represented set are ground objects. The collection
itself may be new, as is the case for the image generic and its
preimages under the two root maps.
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

def Represents (X : A.N.Domain) (P : M.Domain → Prop) :=
  ∀ y, A.N.mem y X ↔ ∃ x, P x ∧ A.e x = y

variable {X Y : A.N.Domain} {P Q : M.Domain → Prop} {x y p F : M.Domain}

include A in
theorem ground_kp : M.Models KP := ZF.modelsKP (ZFC.models_zf_l A.P.z)

theorem mem_iff : A.N.mem (A.e x) (A.e y) ↔ M.mem x y :=
  image_member_l A.e A.map.inj A.map.full

theorem entry_iff : Rd_entry_d x y F ↔ Rd_entry_d (A.e x) (A.e y) (A.e F) :=
  image_entry_iff_l A.e A.map.inj A.map.full (KP.exists_pair A.ground_kp) A.map.zfc.1 x y F

theorem pair_iff : KPair_d M p x y ↔ KPair_d A.N (A.e p) (A.e x) (A.e y) :=
  image_kpair_iff_l A.ground_kp A.map.zfc.1 A.e A.map.inj A.map.full

theorem represents_ground (X : M.Domain) : A.Represents (A.e X) (fun p => M.mem p X) :=
  A.map.full _

theorem filter_set : ∃ G, A.Represents G A.U := by
  have z := ZFC.models_zf_l A.P.z
  obtain ⟨τ,name⟩ := gname_exists_l z (A.P.stable A.last).1.base
  obtain ⟨G,gv⟩ := name_value_l (R := A.V) (z := A.D) (U := A.U) name.1
  exact ⟨G,gname_value_l z (A.P.stable A.last).1.order A.gen name gv A.e A.map.checks⟩

variable {A}

theorem Represents.read (t : A.Represents X P) : A.N.mem (A.e x) X ↔ P x := by
  refine (t _).trans ⟨?_,fun p => ⟨x,p,rfl⟩⟩
  rintro ⟨y,h,k⟩
  exact A.map.inj k ▸ h

theorem Represents.preimage (t : A.Represents X P) (F : M.Domain) :
    ∃ Y, A.Represents Y (Live F P) := by
  let L := A.e F
  have Z := ZFC.models_zf_l A.map.zfc
  obtain ⟨W,w⟩ := KP.exists_union (ZF.modelsKP Z) L
  obtain ⟨B,b⟩ := KP.exists_union (ZF.modelsKP Z) W
  obtainₛ Y, r := ⟪x ∈ B | ∃ y ∈ X, rd_entry0_sat_l(x,y,L)⟫
  refine ⟨Y,fun x => (r x).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,y,k,l⟩
    obtain ⟨a,c,u,rfl,rfl⟩ := image_entry_pull_l A.ground_kp A.map.zfc.1 A.e A.map.inj A.map.full l
    exact ⟨a,⟨c,u,t.read.mp k⟩,rfl⟩
  rintro ⟨a,⟨c,k,l⟩,rfl⟩
  have s := A.entry_iff.mp k
  exact ⟨(rd_entry_bound_l w b s).1,A.e c,t.read.mpr l,s⟩

theorem Represents.image (t : A.Represents X P) (F : M.Domain) :
    ∃ Y, A.Represents Y (Presentation.Image F P) := by
  let L := A.e F
  have Z := ZFC.models_zf_l A.map.zfc
  obtain ⟨W,w⟩ := KP.exists_union (ZF.modelsKP Z) L
  obtain ⟨B,b⟩ := KP.exists_union (ZF.modelsKP Z) W
  obtainₛ Y, r := ⟪y ∈ B | ∃ x ∈ X, rd_entry0_sat_l(x,y,L)⟫
  refine ⟨Y,fun y => (r y).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,x,k,l⟩
    obtain ⟨a,c,u,rfl,rfl⟩ := image_entry_pull_l A.ground_kp A.map.zfc.1 A.e A.map.inj A.map.full l
    exact ⟨c,⟨a,t.read.mp k,u⟩,rfl⟩
  rintro ⟨c,⟨a,l,k⟩,rfl⟩
  have s := A.entry_iff.mp k
  exact ⟨(rd_entry_bound_l w b s).2,A.e a,t.read.mpr l,s⟩

end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
