import Formalizations.CHBracket.RelativeCoding

/-!
# A large set of rows agreeing on a short block of columns

Each column can be read in the source. The ambient structure constructs
the graph choosing a side of each column. This graph is short, so its
intersection belongs to the measure.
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

set_predicate Bit_d / bit_m (κ D R i) in S :=
  ⟪∃ A ∈ D, ∀ x, x ∈ A ↔ x ∈ κ ∧ rd_entry0_sat_l(x,i,R)⟫

set_predicate Side_d / side_m (κ D R i C) in S :=
  ⟪∀ x, x ∈ C ↔ x ∈ κ ∧ (rd_entry0_sat_l(x,i,R) ↔ bit_sat_l(κ,D,R,i))⟫

namespace Frame
variable (W : Frame (S := S) κ)

theorem side {R i} (r : S.mem R W.U) (m : S.mem i κ) :
    ∃ C, S.mem C W.D ∧ Side_d (S := S) κ W.D R i C := by
  obtain ⟨A,a,t⟩ := W.column r m
  by_cases b : Bit_d (S := S) κ W.D R i
  · have j := b
    obtain ⟨B,u,f⟩ := b
    exact ⟨B,u,fun x => (f x).trans (and_congr Iff.rfl (by simp [j]))⟩
  rcases W.decides a (fun x h => ((t x).mp h).1) with positive|⟨C,c,f⟩
  · exact False.elim (b ⟨_,positive,t⟩)
  refine ⟨C,c,fun x => (f x).trans (and_congr_right fun k => ?_)⟩
  rw [t x,and_iff_right k]
  simp [b]

end Frame

namespace Source
variable (W : Source (S := S) κ)

theorem block {R a} (r : S.mem R W.U) (m : S.mem a κ) :
    ∃ C, S.mem C W.D ∧ ∀ x, S.mem x C → ∀ i, S.mem i a →
      (Rd_entry_d x i R ↔ Bit_d (S := S) κ W.D R i) := by
  have z := W.zf
  let I := kp_pair_l W.kp
  let L := W.D
  have total (i) (t : S.mem i a) := W.side r (W.ord.transitive a m _ t)
  have unique (i B C) (b : Side_d (S := S) κ L R i B) (c : Side_d (S := S) κ L R i C) :
      B = C := z.1.eq_of_same_members _ _ fun x => (b x).trans (c x).symm
  obtainₛ f, ff, spec := ⟪i ∈ a ↦ B ∈ L | side_sat_l(κ,L,R,i,B)⟫ using I
  case bound =>
    intro i B hi h
    obtain ⟨C,c,t⟩ := total _ hi
    exact unique i C B t h ▸ c
  obtain ⟨C,d,k⟩ := W.meet m (fn0_of_function_l W.kp ff)
  refine ⟨_,d,fun x hx i hi => ?_⟩
  obtain ⟨B,_,e⟩ := ff.2.2 i hi
  exact ((((spec _ _).mp e).2 x).mp (((k _).mp hx).2 _ hi _ e)).2

end Source

namespace Frame
variable (W : Frame (S := S) κ)

theorem two_points {C} (c : S.mem C W.D) :
    ∃ x y, S.mem x C ∧ S.mem y C ∧ x ≠ y := by
  obtain ⟨x,m⟩ := W.positive c
  obtain ⟨A,u,f⟩ := W.omit_point ((W.internal _ c).2 x m)
  obtain ⟨B,v,g⟩ := W.intersect c u
  obtain ⟨y,t⟩ := W.positive v
  obtain ⟨b,d⟩ := (g y).mp t
  exact ⟨_,_,m,b,((f _).mp d).2.symm⟩

end Frame
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
