import Formalizations.CHBracket.RelativeTrace
import Formalizations.CHBracket.RelativeSquare

/-!
# A set coding the second filter in the ground

The row test is applied at the inner index. Separation in the
ambient model selects precisely the measured tables from the source.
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

set_predicate Fubini_d / fubini_m (D R) in S :=
  ⟪∃ A ∈ D, ∀ i ∈ A, ∃ B ∈ D, ∀ j ∈ B, rd_entry0_sat_l(i,j,R)⟫

namespace Frame
variable (W : Frame (S := S) κ)

def box := W.square.choose.val

theorem box_mem : S.mem W.box W.U := W.square.choose.property

theorem box_iff (p) : S.mem p W.box ↔ ∃ i, S.mem i κ ∧ ∃ j, S.mem j κ ∧ KPair_d S p i j := by
  obtain ⟨_,_,_,a,_⟩ := W.square.choose_spec
  exact grid_iff W.kp a.2.1 p

def pair (i j : S.Domain) := ((kp_pair_l W.kp).total i j).choose
theorem paired (i j) : KPair_d S (W.pair i j) i j := ((kp_pair_l W.kp).total i j).choose_spec

theorem in_box {i j} (m : S.mem i κ) (n : S.mem j κ) : S.mem (W.pair i j) W.box :=
  (W.box_iff _).mpr ⟨_,m,_,n,W.paired _ _⟩

theorem pair_entry (i j R) : S.mem (W.pair i j) R ↔ Rd_entry_d i j R := by
  refine ⟨fun h => ⟨_,W.paired _ _,h⟩,?_⟩
  rintro ⟨p,c,m⟩
  rw [kpair_unique_l S W.zfc.1 (W.paired i j) c]
  exact m

theorem pair_inj {i j k l} (h : W.pair i j = W.pair k l) : i = k ∧ j = l :=
  (kp_pair_l W.kp).injective (W.paired i j) (h.symm ▸ W.paired k l)

theorem fubini_exists : ∃ E, ∀ R, S.mem R E ↔ S.mem R W.U ∧
    S.MemberSubset R W.box ∧ Fubini_d (S := S) W.D R := by
  have z := W.zf
  let I := W.box
  let A := W.U
  let B := W.D
  obtainₛ E, h := ⟪R ∈ A | R ⊆ I ∧ fubini_sat_l(B,R)⟫
  exact ⟨E,h⟩

def second := W.fubini_exists.choose

theorem second_iff (R) : S.mem R W.second ↔ S.mem R W.U ∧ S.MemberSubset R W.box ∧
    W.single.Big (fun i => W.single.Big (fun j => S.mem (W.pair i j) R)) := by
  refine (W.fubini_exists.choose_spec R).trans (and_congr_right' (and_congr_right' ?_))
  exact W.single.congr fun i _ => W.single.congr fun j _ => (W.pair_entry i j R).symm

theorem second_point {R} (r : S.mem R W.second) :
    ∃ i j, S.mem i κ ∧ S.mem j κ ∧ S.mem (W.pair i j) R := by
  obtain ⟨i,m,t⟩ := W.single.point (((W.second_iff _).mp r).2.2)
  obtain ⟨j,n,h⟩ := W.single.point t
  exact ⟨_,_,m,n,h⟩

theorem second_neg {R} (r : S.mem R W.U) :
    W.single.Big (fun i => W.single.Big (fun j => ¬ S.mem (W.pair i j) R)) ↔
      ¬ W.single.Big (fun i => W.single.Big (fun j => S.mem (W.pair i j) R)) := by
  simp only [W.pair_entry]
  exact W.trace_neg r

end Frame
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
