import Formalizations.CHBracket.RelativeFailure

/-!
# Reading arbitrary first-power labels at the seed

Every set in the first ultrapower determines a table in the source.
The table tests membership on the entire first image of the cardinal.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

namespace Power
variable {W : Frame (S := S) κ} (A : Power W.single)

theorem seed_label {Y} (m : S.mem Y A.U) :
    ∃ X : W.X.Domain, ∀ p, S.mem p A.firstImage →
      (Rd_entry_d κ p (A.j X).val ↔ S.mem p Y) := by
  obtain ⟨f,rfl⟩ := A.covers m
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  let F := f.graph
  obtain ⟨P,e⟩ := KP.kprod_exists_l K W.K W.K
  obtainₛ X, t := ⟪p ∈ P | ∃ i j, kpair0_sat_l(p,i,j) ∧ ∃ y, Rd_entry_d(i,y,F) ∧ j ∈ y⟫ via sep
  have x : Table W.K W.K X (fun i j => ∃ y, Rd_entry_d i y F ∧ W.X.mem j y) := cut_table K e t
  refine ⟨X,fun p k => ?_⟩
  obtain ⟨g,rfl⟩ := A.covers (A.image_down k)
  rw [A.first_test X g,A.mem_iff g f]
  have z (i) (h : S.mem i κ) (v : S.mem (W.single.val g i).val κ) :
      Rd_entry_d i (W.single.val g i).val X.val ↔
        W.X.mem (W.single.val g i) (W.single.val f i) := by
    refine (W.rectangle x h v).trans ⟨?_,fun a => ⟨_,W.single.eval_at f ⟨_,W.small h⟩ h,a⟩⟩
    rintro ⟨y,l,a⟩
    have r : W.single.val f i = y := W.single.read_at f l
    exact r.symm ▸ a
  have b := (A.below_iff g).mp k
  exact ⟨fun a => W.single.mono (W.single.both.mpr ⟨b,a⟩) (fun i h v => (z i h v.1).mp v.2),
    fun a => W.single.mono (W.single.both.mpr ⟨b,a⟩) (fun i h v => (z i h v.1).mpr v.2)⟩

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
