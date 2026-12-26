import MorassTwoCutAction
import MorassDescend

/-! # The points of the translated tail

Let t be a lower arrow from i to a, and let V be the width at a.
A point on the copy of row j is a pair (c,y) with y in V.
For a lower map f from i to j the first component is the downward
closure of f on the inputs where t is at most y. At j = i we take
the identity directly. Equal pairs generated in different ways
are identified before their lexicographic order is enumerated.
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

set_predicate PreCut_d / morassTwoPreCut_m (t y s) in M :=
  ⟪∀ x, x ∈ s ↔ ∃ z, rd_entry0_sat_l(x,z,t) ∧ Le_d(z,y)⟫

set_predicate CopyPoint_d / morassTwoCopyPoint_m (D i t V j c y) in M :=
  ⟪y ∈ V ∧ ∃ s, PreCut_d(t,y,s) ∧
    ((Same_d(i,j) ∧ Same_d(s,c)) ∨ ∃ f, Map_d(D,i,j,f) ∧ CutAction_d(f,s,c))⟫

set_predicate Tag_d / morassTwoTag_m (D i t j x y) in M :=
  ⟪∃ r, ((Same_d(i,j) ∧ Same_d(r,x)) ∨ Edge_d(D,i,r,j,x)) ∧ rd_entry0_sat_l(r,y,t)⟫

set_predicate SlotLt_d / morassTwoSlotLt_m (c y d z) in M :=
  ⟪c ∈ d ∨ (Same_d(c,d) ∧ y ∈ z)⟫

namespace PreCut_d

theoremₛ unique (p : PreCut_d t y s) (Z : M.Models ZF) (q : PreCut_d t y r) :
    s = r := Z.1.eq_of_same_members _ _ fun x => (p x).trans (q x).symm

theoremₛ make (Z : M.Models ZF) (ou : M.IsOrdinal u) (oy : M.IsOrdinal y)
    (at' : Arrow_d u V t) : ∃ s, Le_d s u ∧ PreCut_d t y s := by
  obtainₛ s, read := ⟪x ∈ u | ∃ z, rd_entry0_sat_l(x,z,t) ∧ Le_d(z,y)⟫
  have sub : M.MemberSubset s u := fun _ m => ((read _).mp m).1
  have pre : PreCut_d t y s := by
    intro x
    refine (read x).trans ⟨And.right,fun q => ⟨?_,q⟩⟩
    obtain ⟨_,e,_⟩ := q
    exact (at'.fn.bound_l e).1
  have tr : M.TransitiveSet s := by
    intro x xs r rx
    obtain ⟨z,xz,zy⟩ := (pre _).mp xs
    obtain ⟨b,rb⟩ := at'.get (ou.transitive _ (sub _ xs) _ rx)
    exact (pre _).mpr ⟨b,rb,.inr (zy.below oy ((at'.strict rb xz).mp rx))⟩
  have os := KP.ordinal_of_transitive_l (ZF.modelsKP Z) tr (fun _ m => ou.mem (sub _ m))
  exact ⟨s,Le_d.of_sub Z os ou sub,pre⟩

theoremₛ at_value (Z : M.Models ZF) (ou : M.IsOrdinal u) (at' : Arrow_d u V t)
    (ry : Rd_entry_d r y t) (sr : M.SuccessorOf s r) : PreCut_d t y s := by
  intro x
  rw [Le_d.pred Z sr]
  constructor
  · rintro (rfl|xr)
    · exact ⟨y,ry,.inl rfl⟩
    obtain ⟨z,xz⟩ := at'.get (ou.transitive _ (at'.fn.bound_l ry).1 _ xr)
    exact ⟨z,xz,.inr ((at'.strict xz ry).mp xr)⟩
  rintro ⟨z,xz,rfl|zy⟩
  · exact .inl (at'.inj Z ou xz ry)
  exact .inr ((at'.strict xz ry).mpr zy)

theoremₛ mono (p : PreCut_d t y s) (q : PreCut_d t z r) (oz : M.IsOrdinal z)
    (yz : M.mem y z) : M.MemberSubset s r := by
  intro x m
  obtain ⟨d,xd,dy⟩ := (p x).mp m
  exact (q x).mpr ⟨d,xd,.inr (dy.inside oz yz)⟩

end PreCut_d

/-- The original diagram through its old endpoint, with the one
incoming arrow that will determine the right branch. -/
structure Insertion (Z : M.Models ZF) (D H i a t V : M.Domain) : Prop
    extends Stage Z D H where
  last : M.mem a H
  enter : Map_d D i a t
  width : ∃ A, Cell_d D a V A

namespace Insertion
variable (ins : Insertion Z D H i a t V)
include ins

theoremₛ first : M.mem i H := ins.down ins.last ins.enter.1

theoremₛ final_ord : M.IsOrdinal V := by
  obtain ⟨_,c⟩ := ins.width
  exact (ins.row ins.last c).1

theoremₛ incoming (di : Cell_d D i u A) : Arrow_d u V t := by
  obtain ⟨_,c⟩ := ins.width
  exact ins.arrow ins.last di c ins.enter

theoremₛ tag_mem (tag : Tag_d D i t j x y) : M.mem y V := by
  obtain ⟨_,_,c⟩ := ins.cell ins.first
  obtain ⟨_,_,m⟩ := tag
  exact ((ins.incoming c).fn.bound_l m).2

theoremₛ tag (ij : Le_d i j) (jh : M.mem j H) (xj : Pt_d D j x) :
    ∃ y, Tag_d D i t j x y := by
  rcases ij with rfl|ij
  · obtain ⟨y,e⟩ := ins.get ins.last ins.enter xj
    exact ⟨y,x,.inl ⟨rfl,rfl⟩,e⟩
  obtain ⟨r,h⟩ := ins.toStage.reaches jh _ ij x xj
  obtain ⟨y,e⟩ := ins.get ins.last ins.enter (ins.toStage.pts jh h).1
  exact ⟨y,r,.inr h,e⟩

theoremₛ tag_unique (jh : M.mem j H) (b : Tag_d D i t j x y)
    (d : Tag_d D i t j x z) : y = z := by
  obtain ⟨r,p,ry⟩ := b
  obtain ⟨s,q,sz⟩ := d
  have rs : r = s := by
    rcases p with ⟨ij,rx⟩|p <;> rcases q with ⟨ij',sx⟩|q
    · exact rx.trans sx.symm
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) j (ij ▸ q.lt)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) j (ij' ▸ p.lt)).elim
    exact ins.toStage.uniq jh p q
  exact ins.value ins.last ins.enter (rs ▸ ry) sz

theoremₛ tag_pass (kh : M.mem k H) (leg : Map_d D j k e) (xu : Rd_entry_d x u e)
    (p : Tag_d D i t j x y) : Tag_d D i t k u y := by
  obtain ⟨r,rX,b⟩ := p
  refine ⟨r,.inr ?_,b⟩
  rcases rX with ⟨rfl,rfl⟩|p
  · exact ⟨e,leg,xu⟩
  exact ins.toStage.join kh p ⟨e,leg,xu⟩

theoremₛ tag_point (jh : M.mem j H) (tag : Tag_d D i t j x y)
    (sx : M.SuccessorOf c x) : CopyPoint_d D i t V j c y := by
  have yV := ins.tag_mem tag
  obtain ⟨r,h,m⟩ := tag
  obtain ⟨u,A,ci⟩ := ins.cell ins.first
  have ou := (ins.row ins.first ci).1
  obtain ⟨s,_,sr⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (ou.mem ((ins.incoming ci).fn.bound_l m).1)
  refine ⟨yV,s,PreCut_d.at_value Z ou (ins.incoming ci) m sr,?_⟩
  rcases h with ⟨rfl,rfl⟩|⟨f,mf,rx⟩
  · exact .inl ⟨rfl,same_successor Z sr sx⟩
  obtain ⟨w,B,cj⟩ := ins.cell jh
  exact .inr ⟨f,mf,CutAction_d.successor (ins.arrow jh ci cj mf) Z rx sr sx (ins.row jh cj).1⟩

theoremₛ pre_bound (c : PreCut_d t y s) (yV : M.mem y V) (di : Cell_d D i u A) :
    Le_d s u := by
  obtain ⟨d,h,p⟩ := PreCut_d.make Z (ins.row ins.first di).1
    (ins.final_ord.mem yV) (ins.incoming di)
  exact p.unique Z c ▸ h

theoremₛ bound (jh : M.mem j H) (cj : Cell_d D j w B) (p : CopyPoint_d D i t V j c y) :
    Le_d c w := by
  obtain ⟨yV,s,cut,⟨rfl,rfl⟩|⟨f,leg,act⟩⟩ := p
  · exact ins.pre_bound cut yV cj
  obtain ⟨u,A,ci⟩ := ins.cell ins.first
  exact act.bounded Z (ins.arrow jh ci cj leg) (ins.row ins.first ci).1
    (ins.row jh cj).1 (ins.pre_bound cut yV ci)

theoremₛ forward (kh : M.mem k H) (e' : Map_d D j k e)
    (p : CopyPoint_d D i t V j c y) (cd : CutAction_d e c d) : CopyPoint_d D i t V k d y := by
  obtain ⟨yV,s,cut,leg⟩ := p
  refine ⟨yV,s,cut,.inr ?_⟩
  rcases leg with ⟨rfl,rfl⟩|⟨f,n,r⟩
  · exact ⟨e,e',cd⟩
  obtain ⟨g,m,pr⟩ := ins.compose kh n e'
  obtain ⟨_,_,a'⟩ := ins.cell ins.first
  obtain ⟨_,_,b'⟩ := ins.cell (ins.down kh e'.1)
  obtain ⟨_,_,c'⟩ := ins.cell kh
  exact ⟨g,m,r.product cd (ins.arrow (ins.down kh e'.1) a' b' n)
    (ins.arrow kh b' c' e') (ins.arrow kh a' c' m) pr (ins.row kh c').1⟩

theoremₛ pull (kh : M.mem k H) (ij : Le_d i j) (jk : M.mem j k)
    (p : CopyPoint_d D i t V k d y) :
    ∃ c e, CopyPoint_d D i t V j c y ∧ Map_d D j k e ∧ CutAction_d e c d := by
  obtain ⟨yV,s,cut,q⟩ := p
  have jh := ins.down kh jk
  rcases q with ⟨rfl,_⟩|⟨g,m,act⟩
  · exact (ij.not_lt Z (ins.ord.mem jh) jk).elim
  rcases ij with rfl|ij
  · exact ⟨s,g,⟨yV,s,cut,.inl ⟨rfl,rfl⟩⟩,m,act⟩
  obtain ⟨f,e,n,r,pr⟩ := ins.factor kh ij jk m
  obtain ⟨u,A,ci⟩ := ins.cell ins.first
  obtain ⟨v,B,cj⟩ := ins.cell jh
  obtain ⟨w,C,ck⟩ := ins.cell kh
  have af := ins.arrow jh ci cj n
  have ae := ins.arrow kh cj ck r
  have ov := (ins.row jh cj).1
  have ow := (ins.row kh ck).1
  obtain ⟨c,cv,h⟩ := CutAction_d.make Z af ov (ins.row ins.first ci).1 (ins.pre_bound cut yV ci)
  obtain ⟨b,_,a'⟩ := CutAction_d.make Z ae ow ov cv
  obtain rfl := (h.product a' af ae (ins.arrow kh ci ck m) pr ow).unique Z act
  exact ⟨c,e,⟨yV,s,cut,.inr ⟨f,n,h⟩⟩,r,a'⟩

end Insertion

end InfinitaryCombinatorics.Jensen.MorassTwo
