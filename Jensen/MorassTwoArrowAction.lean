import MorassTwoPointAction
import MorassProducts

/-! # Lifting a lower arrow to the copied rows

A lifted arrow acts on the first coordinate by downward closure
and fixes the second coordinate. The rank codes are arbitrary
order enumerations of the two rows.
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


set_predicate Lifted_d / morassTwoLifted_m (R S f x y) in M :=
  ⟪∃ c d z, AtSlot_d(R,c,z,x) ∧ CutAction_d(f,c,d) ∧ AtSlot_d(S,d,z,y)⟫

set_predicate CopyMap_d / morassTwoCopyMap_m (R S v w f g) in M :=
  ⟪Arrow_d(v,w,g) ∧ ∀ x y, rd_entry0_sat_l(x,y,g) ↔ Lifted_d(R,S,f,x,y)⟫

theoremₛ CopyMap_d.unique (p : CopyMap_d R S v w f g) (Z : M.Models ZF)
    (q : CopyMap_d R S v w f h) : g = h := by
  refine p.1.ext Z q.1 fun x y z xy xz => ?_
  exact q.1.eq ((q.2 x y).mpr ((p.2 x y).mp xy)) xz

structure RankStep (Z : M.Models ZF) (D H i a t V j k R S v w f : M.Domain) : Prop where
  ins : Insertion Z D H i a t V
  kh : M.mem k H
  left : CopyRank_d D i t V j R v
  right : CopyRank_d D i t V k S w
  leg : Map_d D j k f

namespace RankStep
variable (step : RankStep Z D H i a t V j k R S v w f)
include step

theoremₛ jh : M.mem j H := step.ins.down step.kh step.leg.1

theoremₛ act (l : AtSlot_d R c z x) : ∃ d y, CutAction_d f c d ∧ AtSlot_d S d z y := by
  obtain ⟨_,_,cj⟩ := step.ins.cell step.jh
  obtain ⟨_,_,ck⟩ := step.ins.cell step.kh
  obtain ⟨d,_,cd⟩ := CutAction_d.make Z (step.ins.arrow step.kh cj ck step.leg)
    (step.ins.row step.kh ck).1 (step.ins.row step.jh cj).1 (step.ins.bound step.jh cj (step.left.read l))
  obtain ⟨y,m⟩ := step.right.get (step.ins.forward step.kh step.leg (step.left.read l) cd)
  exact ⟨d,y,cd,m⟩

theoremₛ total (xv : M.mem x v) : ∃ y, Lifted_d R S f x y := by
  obtain ⟨c,z,l⟩ := step.left.from_rank xv
  obtain ⟨d,y,r,m⟩ := step.act l
  exact ⟨y,c,d,z,l,r,m⟩

theoremₛ single (b : Lifted_d R S f x y) (e : Lifted_d R S f x z) : y = z := by
  obtain ⟨_,_,_,l,r,m⟩ := b
  obtain ⟨_,_,_,l',r',m'⟩ := e
  obtain ⟨rfl,rfl⟩ := step.ins.slot_unique step.jh step.left l l'
  obtain rfl := r.unique Z r'
  exact step.right.unique Z m m'

theoremₛ strict (b : Lifted_d R S f x y) (e : Lifted_d R S f u r)
    (xu : M.mem x u) : M.mem y r := by
  obtain ⟨_,_,_,l,h,m⟩ := b
  obtain ⟨_,_,_,l',h',m'⟩ := e
  apply (step.right.lt m m').mp
  rcases (step.left.lt l l').mpr xu with ab|⟨rfl,ab⟩
  · obtain ⟨_,_,cj⟩ := step.ins.cell step.jh
    obtain ⟨_,_,ck⟩ := step.ins.cell step.kh
    exact .inl (h.strict h' Z (step.ins.arrow step.kh cj ck step.leg)
      (step.ins.row step.jh cj).1 (step.ins.row step.kh ck).1 (step.ins.bound step.jh cj (step.left.read l')) ab)
  exact .inr ⟨h.unique Z h',ab⟩

theoremₛ make : ∃ g, CopyMap_d R S v w f g := by
  let I := pairs Z
  obtainₛ g, fn, read := ⟪x ∈ v ↦ y ∈ w | Lifted_d(R,S,f,x,y)⟫ using I
  case total => exact fun _ h => step.total h
  case unique => exact fun _ _ _ _ m n => step.single m n
  case bound =>
    rintro _ _ _ ⟨_,_,_,_,_,r⟩
    exact step.right.mem r
  have spec : ∀ x y, Rd_entry_d x y g ↔ Lifted_d R S f x y := by
    intro x y
    refine (read x y).trans ⟨And.right,fun r => ⟨?_,r⟩⟩
    obtain ⟨_,_,_,l,_,_⟩ := r
    exact step.left.mem l
  have fg := fn0_of_function_l (ZF.modelsKP Z) fn
  refine ⟨g,⟨fg,?_⟩,spec⟩
  intro x u y r xy ur
  have b := (spec x y).mp xy
  have e := (spec u r).mp ur
  refine ⟨step.strict b e,fun yr => ?_⟩
  rcases step.left.1.compare_eq_l Z.1 (fg.bound_l xy).1 (fg.bound_l ur).1 with rfl|xu|ux
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (step.single b e ▸ yr)).elim
  · exact xu
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _
    ((step.right.1.mem (fg.bound_l xy).2).transitive _ (step.strict e b ux) _ yr)).elim

theoremₛ natural (m : CopyMap_d R S v w f g)
    (xy : Rd_entry_d x y f) (b : Bar_d D i t j R x u) (e : Bar_d D i t k S y r) :
    Rd_entry_d u r g := by
  obtain ⟨c,z,s,tag,l⟩ := b
  obtain ⟨d,_,s',tag',l'⟩ := e
  obtain rfl := step.ins.tag_unique step.kh (step.ins.tag_pass step.kh step.leg xy tag) tag'
  obtain ⟨_,_,cj⟩ := step.ins.cell step.jh
  obtain ⟨_,_,ck⟩ := step.ins.cell step.kh
  exact (m.2 _ _).mpr ⟨c,d,z,l,CutAction_d.successor (step.ins.arrow step.kh cj ck step.leg)
    Z xy s s' (step.ins.row step.kh ck).1,l'⟩

end RankStep

namespace Insertion
variable (ins : Insertion Z D H i a t V)
include ins

theoremₛ copy_product (lh : M.mem l H)
    (s : CopyRank_d D i t V k S v)
    (ef : Map_d D j k f) (eg : Map_d D k l g) (eh : Map_d D j l h)
    (pr : Product_d f g h) (p : CopyMap_d R S u v f x)
    (q : CopyMap_d S T v w g y) (o : CopyMap_d R T u w h z) :
    Product_d x y z := by
  intro b c d bc cd
  have kh := ins.down lh eg.1
  obtain ⟨c₁,c₂,b',l₁,h₁,l₂⟩ := (p.2 _ _).mp bc
  obtain ⟨_,c₃,_,l₂',h₂,l₃⟩ := (q.2 _ _).mp cd
  obtain ⟨rfl,rfl⟩ := ins.slot_unique kh s l₂ l₂'
  obtain ⟨_,_,cj⟩ := ins.cell (ins.down kh ef.1)
  obtain ⟨_,_,ck⟩ := ins.cell kh
  obtain ⟨_,_,cl⟩ := ins.cell lh
  exact (o.2 _ _).mpr ⟨c₁,c₃,b',l₁,h₁.product h₂ (ins.arrow kh cj ck ef)
    (ins.arrow lh ck cl eg) (ins.arrow lh cj cl eh) pr (ins.row lh cl).1,l₃⟩

theoremₛ bar_inj (jh : M.mem j H) (rank : CopyRank_d D i t V j R w)
    (p : Bar_d D i t j R x q) (r : Bar_d D i t j R z q) : x = z := by
  have src : ∀ {v}, Bar_d D i t j R v q → Pt_d D j v := by
    rintro _ ⟨_,_,_,tag,_⟩
    exact ins.tag_source jh tag
  obtain ⟨_,_,cj,h⟩ := src p
  have m := ins.point jh cj (src r)
  rcases (ins.row jh cj).1.compare_eq_l Z.1 h m with e|xz|zx
  · exact e
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (ins.bar_strict jh rank p r xz)).elim
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (ins.bar_strict jh rank r p zx)).elim

theoremₛ copy_inj (kh : M.mem k H) (ij : Le_d i j)
    (r : CopyRank_d D i t V j R v) (s : CopyRank_d D i t V k S w)
    (ef : Map_d D j k f) (eg : Map_d D j k g)
    (p : CopyMap_d R S v w f x) (q : CopyMap_d R S v w g x) :
    f = g := by
  have jh := ins.down kh ef.1
  obtain ⟨_,_,cj⟩ := ins.cell jh
  obtain ⟨_,_,ck⟩ := ins.cell kh
  have ik : Le_d i k := .inr (ij.inside (ins.ord.mem kh) ef.1)
  refine (ins.arrow kh cj ck ef).ext Z (ins.arrow kh cj ck eg) ?_
  intro y z u yz yu
  obtain ⟨a',b⟩ := ins.bar ij jh r (ins.bounds kh ef yz).1
  obtain ⟨b',c⟩ := ins.bar ik kh s (ins.bounds kh ef yz).2
  obtain ⟨c',d⟩ := ins.bar ik kh s (ins.bounds kh eg yu).2
  obtain rfl := p.1.eq (RankStep.natural ⟨ins,kh,r,s,ef⟩ p yz b c)
    (RankStep.natural ⟨ins,kh,r,s,eg⟩ q yu b d)
  exact ins.bar_inj kh s c d

end Insertion

end InfinitaryCombinatorics.Jensen.MorassTwo
