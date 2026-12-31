import Formalizations.CHBracket.RelativeIndex
import Formalizations.CHBracket.RelativeRows

/-!
# Weak amenability and the outer quantifier

For each relation in the source the full set of indices having
a large row belongs to the source. A complementary row can be
chosen whenever the corresponding index is missing.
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

namespace Frame
variable (W : Frame (S := S) κ)

theorem row {R i} (r : S.mem R W.U) (m : S.mem i κ) :
    ∃ A, S.mem A W.U ∧ Fiber_d (S := S) κ R i A := by
  let a : W.X.Domain := ⟨_,W.small m⟩
  let b : W.X.Domain := ⟨_,r⟩
  let d := W.K
  have K := W.base
  have sep : Sep_schema_d W.X := W.separation
  obtainₛ C, c := ⟪x ∈ d | Rd_entry_d(a,x,b)⟫ via sep
  refine ⟨_,C.property,fun x => ?_⟩
  constructor
  · intro w
    let v : W.X.Domain := ⟨_,W.down C.property w⟩
    exact ⟨((c v).mp w).1,(W.entry_iff _ _ _).mp ((c v).mp w).2⟩
  rintro ⟨w,q⟩
  let v : W.X.Domain := ⟨_,W.small w⟩
  exact (c v).mpr ⟨w,(W.entry_iff a v b).mpr q⟩

theorem trace {R} (r : S.mem R W.U) :
    ∃ C, S.mem C W.U ∧ ∀ i, S.mem i C ↔ S.mem i κ ∧ W.single.Big (fun j => Rd_entry_d i j R) := by
  obtain ⟨g,m,t,f⟩ := W.rows W.mem W.mem r
  have sub : Subsets_d S κ κ g := by
    intro i _ A h x v
    exact ((f i A (link.mp h) x).mp v).1
  obtain ⟨C,c,u⟩ := W.amenable _ m t sub
  refine ⟨_,c,fun i => (u _).trans (and_congr_right fun k => ?_)⟩
  constructor
  · rintro ⟨A,a,h⟩
    exact ⟨_,a,fun j b => ((f i A (link.mp h) j).mp b).2⟩
  intro b
  obtain ⟨A,h,l⟩ := W.row r k
  obtain ⟨B,e,_⟩ := t.2 _ k
  have eq := W.zfc.1.eq_of_same_members A B
    (fun x => (l x).trans (f i B (link.mp e) x).symm)
  exact ⟨A,(W.single.read h l).mpr b,eq.symm ▸ e⟩

theorem missing {R i} (r : S.mem R W.U) (m : S.mem i κ) :
    W.single.Big (fun j => ¬ Rd_entry_d i j R) ↔ ¬ W.single.Big (fun j => Rd_entry_d i j R) := by
  obtain ⟨_,v,f⟩ := W.row r m
  exact W.single.complement v f

theorem trace_neg {R} (r : S.mem R W.U) :
    W.single.Big (fun i => W.single.Big (fun j => ¬ Rd_entry_d i j R)) ↔
      ¬ W.single.Big (fun i => W.single.Big (fun j => Rd_entry_d i j R)) := by
  obtain ⟨_,m,t⟩ := W.trace r
  exact (W.single.congr fun i k => W.missing r k).trans (W.single.complement m t)

end Frame
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
