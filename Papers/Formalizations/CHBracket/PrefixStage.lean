import Formalizations.CHBracket.PrefixData

/-!
# The intermediate generic extension as a full submodel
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
open Axiomatization Axiomatization.Inside
variable {X Y F γ i B R : M.Domain} {Z W : A.N.Domain}

structure Stage (A : Mixed M) (i : M.Domain) where
  B : M.Domain
  R : M.Domain
  early : M.mem i A.length
  row : A.P.Row i B R
  j : (A.P.ext B R (fun p => M.mem p B ∧ A.U p)).Domain → A.N.Domain
  pre : PrefixMap A.P.z B R A.D A.V A.U j
  e : M.Domain → (A.P.ext B R (fun p => M.mem p B ∧ A.U p)).Domain
  map : A.P.Ground B R (fun p => M.mem p B ∧ A.U p) e

theorem stage_at (m : M.mem i A.length) (r : A.P.Row i B R) :
    ∃ t : A.Stage i, t.B = B ∧ t.R = R := by
  obtain ⟨j,h⟩ := prefix_model A.P.z (A.P.stable r).1.order (A.P.stable A.last).1.order
    (A.P.linked r A.last (A.P.ordinal.transitive.memberSubset m)) A.gen
  obtain ⟨e,k⟩ := A.P.ground r h.generic
  exact ⟨⟨B,R,m,r,j,h,e,k⟩,rfl,rfl⟩

theorem stage (m : M.mem i A.length) : Nonempty (A.Stage i) := by
  obtain ⟨B,R,r⟩ := A.P.row ((A.P.next _).mpr (.inl m))
  obtain ⟨t,_⟩ := A.stage_at m r
  exact ⟨t⟩

namespace Stage
variable {A : Mixed M} (t : A.Stage i)

abbrev N := A.P.ext t.B t.R (fun p => M.mem p t.B ∧ A.U p)

theorem commute (x : M.Domain) : t.j (t.e x) = A.e x :=
  A.P.commute t.row t.pre A.map t.map x

theorem mem_iff {x y} : A.N.mem (t.j x) (t.j y) ↔ t.N.mem x y :=
  image_member_l t.j t.pre.injective t.pre.full

theorem entry_iff {x y F} :
    Rd_entry_d x y F ↔ Rd_entry_d (t.j x) (t.j y) (t.j F) :=
  image_entry_iff_l t.j t.pre.injective t.pre.full
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l t.map.zfc))) A.map.zfc.1 x y F

theorem check_mem {x y} : t.N.mem (t.e x) (t.e y) ↔ M.mem x y :=
  image_member_l t.e t.map.inj t.map.full

theorem check_entry {x y F} :
    Rd_entry_d x y F ↔ Rd_entry_d (t.e x) (t.e y) (t.e F) :=
  image_entry_iff_l t.e t.map.inj t.map.full (KP.exists_pair A.ground_kp) t.map.zfc.1 x y F

def Contains (Z : A.N.Domain) := ∃ z, t.j z = Z

theorem filter_set :
    ∃ G, ∀ y, t.N.mem y G ↔ ∃ p, (M.mem p t.B ∧ A.U p) ∧ t.e p = y := by
  have z := ZFC.models_zf_l A.P.z
  obtain ⟨τ,name⟩ := gname_exists_l z (A.P.stable t.row).1.base
  obtain ⟨G,gv⟩ := name_value_l (R := t.R) (z := t.B) (U := fun p => M.mem p t.B ∧ A.U p) name.1
  exact ⟨G,gname_value_l z (A.P.stable t.row).1.order t.pre.generic name gv t.e t.map.checks⟩

end Stage
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
