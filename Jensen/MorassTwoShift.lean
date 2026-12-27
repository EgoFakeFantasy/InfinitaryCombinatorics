import MorassTwoProjectMap
import MorassTwoTowerStep

/-! # Rigidity of the shifted branch of a successor row

At a successor the union of the two ranges covers the new width. Thus
the old width and the first moved point determine the entire shifted graph,
including its target ordinal. The least disagreement is taken inside the
model, also when its ordinals are externally ill-founded.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


structure Shift (M : Structure.{u}) (c a b f : M.Domain) : Prop where
  oa : M.IsOrdinal a
  ob : M.IsOrdinal b
  ca : M.mem c a
  ab : M.mem a b
  arr : Arrow_d a b f
  fix : Fixed_d c f
  move : ∃ y, Rd_entry_d c y f ∧ ¬ M.mem y a
  onto : ∀ y, M.mem y b → ¬ M.mem y a → ∃ x, Rd_entry_d x y f

namespace Shift
variable (fstShift : Shift M c a b f) (sndShift : Shift M c a d g)
include fstShift sndShift

theoremₛ no_drop (Z : M.Models ZF) (xy : Rd_entry_d x y f) (xz : Rd_entry_d x z g) :
    ¬ M.mem z y := by
  intro zy
  obtainₛ W, read := ⟪i ∈ a | ∃ u v, rd_entry0_sat_l(i,u,f) ∧
    rd_entry0_sat_l(i,v,g) ∧ v ∈ u⟫
  have bad {i u v} (iu : Rd_entry_d i u f) (iv : Rd_entry_d i v g) (vu : M.mem v u) :
      M.mem i W := (read _).mpr ⟨(fstShift.arr.fn.bound_l iu).1,u,v,iu,iv,vu⟩
  obtain ⟨i,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨_,bad xy xz zy⟩
  obtain ⟨_,u,v,iu,iv,vu⟩ := (read _).mp m
  have va : ¬ M.mem v a := by
    intro va
    obtain ⟨_,cv,out⟩ := sndShift.move
    have ic := sndShift.arr.below_cut Z sndShift.oa sndShift.ca cv out iv va
    have e := (sndShift.arr.eq iv (sndShift.fix _ ic)).trans (fstShift.arr.eq (fstShift.fix _ ic) iu)
    exact KP.mem_irrefl_d (ZF.modelsKP Z) u (e ▸ vu)
  obtain ⟨j,jv⟩ := fstShift.onto _ (fstShift.ob.transitive _ (fstShift.arr.fn.bound_l iu).2 _ vu) va
  have ji := (fstShift.arr.strict jv iu).mpr vu
  obtain ⟨_,jw⟩ := sndShift.arr.get (fstShift.oa.transitive _ (fstShift.arr.fn.bound_l iu).1 _ ji)
  exact min _ (bad jv jw ((sndShift.arr.strict jw iv).mp ji)) ji

theoremₛ value (Z : M.Models ZF) (xy : Rd_entry_d x y f) (xz : Rd_entry_d x z g) :
    y = z := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z)
      (fstShift.ob.mem (fstShift.arr.fn.bound_l xy).2) (sndShift.ob.mem (sndShift.arr.fn.bound_l xz).2) with e|l|l
  · exact e
  · exact (sndShift.no_drop fstShift Z xz xy l).elim
  exact (fstShift.no_drop sndShift Z xy xz l).elim

theoremₛ sub (Z : M.Models ZF) : M.MemberSubset b d := by
  intro y yb
  by_cases ya : M.mem y a
  · exact sndShift.ob.transitive _ sndShift.ab _ ya
  obtain ⟨x,xy⟩ := fstShift.onto _ yb ya
  obtain ⟨_,xz⟩ := sndShift.arr.get (fstShift.arr.fn.bound_l xy).1
  exact (fstShift.value sndShift Z xy xz).symm ▸ (sndShift.arr.fn.bound_l xz).2

theoremₛ unique (Z : M.Models ZF) : b = d ∧ f = g := by
  have e := (Le_d.of_sub Z fstShift.ob sndShift.ob (fstShift.sub sndShift Z)).antisymm Z sndShift.ob
    (Le_d.of_sub Z sndShift.ob fstShift.ob (sndShift.sub fstShift Z))
  subst d
  exact ⟨rfl,graph_eq Z fstShift.arr.fn sndShift.arr.fn fun _ _ _ => fstShift.value sndShift Z⟩

end Shift

theoremₛ Right_d.shift (h : Right_d D a b c m) (Z : M.Models ZF)
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (em : Embedding_d D a b m)
    (p : LevelMap_d a b m f) : Shift M c a b f := by
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z)
  refine ⟨oa,ob,h.1,h.grows em,p.arrow,?_,⟨a,p.entry em h.1 h.2.2.1.1,ir _⟩,?_⟩
  · exact fun _ xc => p.entry em (oa.transitive _ h.1 _ xc) (h.2.1.1 _ xc)
  intro y yb ya
  have ay : Le_d a y := by
    rcases ob.compare_eq_l Z.1 (h.grows em) yb with e|e|e
    · exact .inl e
    · exact .inr e
    exact (ya e).elim
  obtain ⟨x,_,xa,xy⟩ := h.2.2.1.2 _ ay (.inr yb)
  rcases xa with rfl|xa
  · exact (ir _ ((em.level_eq (.inl rfl) xy em.2.1.1) ▸ yb)).elim
  exact ⟨x,p.entry em xa xy⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
