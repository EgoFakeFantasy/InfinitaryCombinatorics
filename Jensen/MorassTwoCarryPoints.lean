import MorassTwoTailDiagram

/-! # Point component of the right embedding

The point component is the identity before i. From i on, use the
rank of the least tag at the successor cut, independently of the
chosen enumeration of this row.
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


set_predicate CarryPoint_d / morassTwoCarryPoint_m (D i t V j x y) in M :=
  ⟪(j ∈ i ∧ Same_d(x,y)) ∨
    (Le_d(i,j) ∧ ∃ R v, CopyRank_d(D,i,t,V,j,R,v) ∧ Bar_d(D,i,t,j,R,x,y))⟫

theoremₛ Bar_d.change (p : Bar_d D i t j R x q) (Z : M.Models ZF)
    (r : CopyRank_d D i t V j R v) (s : CopyRank_d D i t V j S w) :
    Bar_d D i t j S x q := by
  obtain ⟨c,y,a',tag,b'⟩ := p
  exact ⟨c,y,a',tag,r.agree s Z b'⟩

namespace TailTable
variable (ctx : TailTable Z κ D H K i a t V b τ E)
include ctx

theoremₛ old_pt (jh : M.mem j H) : Pt_d E j x ↔ Pt_d D j x := by
  constructor
  · rintro ⟨_,_,c,h⟩
    exact ⟨_,_,(ctx.copy _ jh _ _).mp c,h⟩
  rintro ⟨_,_,c,h⟩
  exact ⟨_,_,(ctx.copy _ jh _ _).mpr c,h⟩

theoremₛ old_index (jh : M.mem j H) : M.mem j K :=
  ((Le_d.pred Z ctx.idx.left).mp jh).inside ctx.idx.big ctx.ab_mem

theoremₛ side (jh : M.mem j H) : M.mem j i ∨ Le_d i j := by
  rcases ctx.ins.ord.compare_eq_l Z.1 ctx.ins.first jh with e|l|l
  · exact .inr (.inl e)
  · exact .inr (.inr l)
  exact .inl l

theoremₛ low_point (ji : M.mem j i) : CarryPoint_d D i t V j x y ↔ x = y := by
  refine ⟨?_,fun e => .inl ⟨ji,e⟩⟩
  rintro (⟨_,e⟩|⟨ij,_⟩)
  · exact e
  exact (ij.not_lt Z (ctx.ins.ord.mem (ctx.ins.down ctx.ins.first ji)) ji).elim

theoremₛ high_point (jh : M.mem j H) (ij : Le_d i j) (r : CopyRank_d D i t V j R v) :
    CarryPoint_d D i t V j x y ↔ Bar_d D i t j R x y := by
  refine ⟨?_,fun e => .inr ⟨ij,R,v,r,e⟩⟩
  rintro (⟨ji,_⟩|⟨_,_,_,s,h⟩)
  · exact (ij.not_lt Z (ctx.ins.ord.mem jh) ji).elim
  exact h.change Z s r

theoremₛ carry (jh : M.mem j H) (lab : Pt_d E j x) :
    ∃ y, CarryPoint_d D i t V j x y := by
  rcases ctx.side jh with ji|ij
  · exact ⟨x,.inl ⟨ji,rfl⟩⟩
  obtain ⟨_,_,r⟩ := ctx.rank jh
  obtain ⟨y,m⟩ := ctx.ins.bar ij jh r ((ctx.old_pt jh).mp lab)
  exact ⟨y,(ctx.high_point jh ij r).mpr m⟩

theoremₛ carry_eq (jh : M.mem j H)
    (p : CarryPoint_d D i t V j x y) (q : CarryPoint_d D i t V j x z) : y = z := by
  rcases ctx.side jh with ji|ij
  · exact ((ctx.low_point ji).mp p).symm.trans ((ctx.low_point ji).mp q)
  obtain ⟨_,_,r⟩ := ctx.rank jh
  exact ctx.ins.bar_unique jh r ((ctx.high_point jh ij r).mp p) ((ctx.high_point jh ij r).mp q)

theoremₛ carry_label (l : Rd_entry_d j u τ) (lab : Pt_d E j x)
    (p : CarryPoint_d D i t V j x y) : Pt_d E u y := by
  rcases p with ⟨ji,rfl⟩|⟨ij,_,_,r,h⟩
  · exact (ctx.idx.map.eq (ctx.idx.fixed _ ji) l) ▸ lab
  obtain ⟨_,c⟩ := ctx.encode ij l r
  exact ⟨_,_,c,h.mem r⟩

theoremₛ carry_strict (jh : M.mem j H)
    (p : CarryPoint_d D i t V j x u) (q : CarryPoint_d D i t V j y v)
    (xy : M.mem x y) : M.mem u v := by
  rcases ctx.side jh with ji|ij
  · obtain rfl := (ctx.low_point ji).mp p
    obtain rfl := (ctx.low_point ji).mp q
    exact xy
  obtain ⟨_,_,r⟩ := ctx.rank jh
  exact ctx.ins.bar_strict jh r ((ctx.high_point jh ij r).mp p) ((ctx.high_point jh ij r).mp q) xy

theoremₛ carry_first (e : Rd_entry_d x y t) : CarryPoint_d D i t V i x y := by
  obtain ⟨R,r⟩ := ctx.start
  exact .inr ⟨.inl rfl,R,V,r,ctx.ins.start_bar r e⟩

theoremₛ commute (kh : M.mem k H) (ij : Le_d i j)
    (p : Placed_d D i t V j k f g) (xy : Rd_entry_d x y f)
    (l : CarryPoint_d D i t V j x u) (r : CarryPoint_d D i t V k y v) :
    Rd_entry_d u v g := by
  have jh := ctx.ins.down kh p.1.1
  have ik : Le_d i k := .inr (ij.inside (ctx.ins.ord.mem kh) p.1.1)
  obtain ⟨_,_,s⟩ := ctx.rank jh
  obtain ⟨_,_,s'⟩ := ctx.rank kh
  exact RankStep.natural ⟨ctx.ins,kh,s,s',p.1⟩ (p.read Z s s') xy
    ((ctx.high_point jh ij s).mp l) ((ctx.high_point kh ik s').mp r)

end TailTable

end InfinitaryCombinatorics.Jensen.MorassTwo
