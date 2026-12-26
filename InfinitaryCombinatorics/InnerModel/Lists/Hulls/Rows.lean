import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Least
import YesMetaZFC.SetTheory.Ideal.ClubRowUnion
import InfinitaryCombinatorics.InnerModel.Lists.Statement

/-! # The cut sequence of the two hulls

Take the actual intersections with the target ordinal. Each club
point comes with the row that produced it, including the row's
higher hull and the entire lower hull.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (e : Extensional M)

set_predicate WindowRow / windowRow_m (X G F s D p β j a) in M using e :=
  ⟪∃ H, WindowHull(X,G,F,s,D,p,j,H) ∧ ∀ x, x ∈ a ↔ x ∈ β ∧ x ∈ H⟫

end

variable {X F G s D p q i j U V H K A B z : M.Domain}

variable {β a b χ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

include Z in
theoremₛ WindowRow.unique (u : WindowRow (M := M) X G F s D p β j a)
    (v : WindowRow (M := M) X G F s D p β j b) : a = b := by
  haveₛ⟨H,h,r⟩ := u
  haveₛ⟨K,t,w⟩ := v
  obtain rfl := h.unique Z t
  exact Z.1.eq_of_same_members _ _ fun x => (r x).trans (w x).symm

theoremₛ WindowRow.mono (u : WindowRow (M := M) X G F s D p β i a)
    (v : WindowRow (M := M) X G F s D p β j b)
    (ij : M.MemberSubset i j) : M.MemberSubset a b := by
  haveₛ⟨H,h,r⟩ := u
  haveₛ⟨K,t,w⟩ := v
  exact fun x xa => (w x).mpr (And.imp_right (h.mono t ij x) ((r x).mp xa))

include Z in
theoremₛ WindowHull.row (h : WindowHull (M := M) X G F s D p i H)
    (o : M.IsOrdinal β)
    (down : ∀ y, M.mem y β → M.mem y H → M.MemberSubset y H)
    (miss : ¬ M.MemberSubset β H) :
    ∃ a, M.mem a β ∧ WindowRow (M := M) X G F s D p β i a := by
  obtainₛ B,read := ⟪x ∈ β | x ∉ H⟫
  have someB : ∃ x, M.mem x B := by
    apply Classical.byContradiction
    intro no
    exact miss (fun z zb => Classical.byContradiction fun out => no ⟨z,(read z).mpr ⟨zb,out⟩⟩)
  haveₛ⟨a,ab,min⟩ := KP.mem_minimal_exists_d k someB
  haveₛ⟨aβ,out⟩ := (read a).mp ab
  refine ⟨a,aβ,H,h,fun x => ⟨fun xa => ?_,?_⟩⟩
  · have xb := o.transitive a aβ x xa
    exact ⟨xb,Classical.byContradiction fun no => min x ((read x).mpr ⟨xb,no⟩) xa⟩
  rintro ⟨xb,xh⟩
  rcases o.compare_eq_l Z.1 xb aβ with eq | lt | gt
  · exact (out (eq ▸ xh)).elim
  · exact lt
  · exact (out (down x xb xh _ gt)).elim

variable (cl : Rd_closed_d X) (fg : M.IsSetFunctionFromTo I G X X)
    (ff : M.IsSetFunctionFromTo I F X X)
    (sx : M.MemberSubset s X) (dx : M.MemberSubset D X)
    (px : M.mem p X) (ix : M.MemberSubset i X)
include cl fg ff sx dx px ix

theoremₛ WindowRow.limit (oi : M.IsLimitOrdinal i)
    (r : WindowRow (M := M) X G F s D p β i a)
    (x : M.Domain) (xa : M.mem x a) :
    ∃ j, M.mem j i ∧ ∀ b, WindowRow (M := M) X G F s D p β j b → M.mem x b := by
  haveₛ⟨H,h,read⟩ := r
  obtain ⟨xb,xh⟩ := (read x).mp xa
  haveₛ⟨j,ji,K,t,xk⟩ := (h.limit Z cl ff px ix oi fg sx dx x).mp xh
  refine ⟨j,ji,?_⟩
  rintro b ⟨T,u,rd⟩
  exact (rd x).mpr ⟨xb,t.unique Z u ▸ xk⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
