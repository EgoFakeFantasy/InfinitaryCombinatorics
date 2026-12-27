import MorassTwoFirstDrop

/-! # Continuous readings at the first drop

A fixed point map cannot create a new minimum below the old one. At a
positive level the first drop must therefore occur strictly above the
split. Fullness and gap reflection then give a continuous reading from
an earlier horizontal coordinate.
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


set_predicate ReadFloor_d / morassTwoReadFloor_m (D B k y) in M :=
  ⟪∃ d f s v, Leg_d(D,d,y,f) ∧ ReadsCut_d(f,s,v) ∧ RowFloor_d(B,k,v)⟫

namespace FirstDrop
variable (ctx : FirstDrop Z D N U V H p B i u k v w)
include ctx

theoremₛ not_fixed (ij : Le_d i j) (jx : Rd_entry_d j x p) (ky : Rd_entry_d k y p)
    (l : Leg_d U j k m) (xy : Level_d m x y)
    (fix : ∀ t, Label_d D x t → Point_d m x t t) : False := by
  obtain ⟨t,f,h⟩ := ctx.before ij l.1
  have lab := ctx.label f.1 jx
  have step : Rise_d D U p j t k t := ⟨x,y,m,jx,ky,l,xy,lab,fix t lab⟩
  have eq := ctx.rise_eq h step
  obtain ⟨_,_,c,r⟩ := lab
  have vl : Label_d D x v :=
    ⟨_,_,c,(ctx.low.row (ctx.inside jx) c).1.transitive _ r _ (eq ▸ ctx.strict)⟩
  exact ctx.missing ij ⟨x,y,m,jx,ky,l,xy,vl,fix v vl⟩

theoremₛ read_above_split (ln : M.IsLimitOrdinal N) (ij : Le_d i j)
    (jx : Rd_entry_d j x p) (ky : Rd_entry_d k y p) (xa : M.mem x a)
    (an' : M.mem a N) (bn : M.mem b N) (cx : M.mem c x)
    (l : Leg_d U j k m) (xy : Level_d m x y) (em : Embedding_d D a b m)
    (r : Right_d D a b c m) : ReadFloor_d D B k y := by
  have ca := r.2.2.1.1
  have ay := em.2.1.2.1 _ _ _ _ cx (.inr xa) ca xy
  obtain ⟨s,g,leg,sv⟩ := ctx.low.reaches (ctx.inside ky) _ ay _ (ctx.label ctx.last.1 ky)
  obtain ⟨f,cf,img⟩ := r.2.2.2.2 _ _ _ _ _ (.inl rfl) cx (.inr xa) ca xy leg
  have frame : GapFrame Z D N a b m := ⟨ctx.low,ln,an',bn,em⟩
  have q : SquareLeg_d D a m c x a y f g := ⟨.inr xa,cf,ca,xy,img⟩
  refine ⟨a,g,s,v,leg,frame.read_missing q
    (fun _ => frame.reflect_tail q r.2.2.1 (.inl rfl)) ?_ sv,ctx.last⟩
  rintro ⟨d,lab,dv⟩
  exact ctx.missing ij ⟨x,y,m,jx,ky,l,xy,lab,dv⟩

theoremₛ read_right (ln : M.IsLimitOrdinal N) (ij : Le_d i j)
    (jx : Rd_entry_d j x p) (ky : Rd_entry_d k y p) (xa : M.mem x a)
    (an' : M.mem a N) (bn : M.mem b N) (pos : M.mem z x)
    (l : Leg_d U j k m) (xy : Level_d m x y) (em : Embedding_d D a b m)
    (r : Right_d D a b c m) (fix : FixedEntrance_d D c m) : ReadFloor_d D B k y := by
  have cx : M.mem c x := by
    rcases (ctx.low.ord.mem an').compare_eq_l Z.1 r.1 xa with eq|lt|lt
    · subst c
      exact (ctx.not_fixed ij jx ky l xy (fix z pos)).elim
    · exact lt
    exact (ctx.not_fixed ij jx ky l xy (r.2.1.2.1 _ lt)).elim
  exact ctx.read_above_split ln ij jx ky xa an' bn cx l xy em r

theoremₛ read_step (ln : M.IsLimitOrdinal N) (good : GoodEntrances_d D U H)
    (s : M.SuccessorOf k j) (jx : Rd_entry_d j x p) (ky : Rd_entry_d k y p)
    (pos : M.mem z x) : ReadFloor_d D B k y := by
  have jk := s.predecessor_mem
  have ij := (Le_d.pred Z s).mp ctx.riseTo.lt
  have kh := ctx.path.idx ky
  have jh := ctx.path.idx jx
  obtain ⟨a,A,cj,xa⟩ := ctx.coordinate jx
  obtain ⟨b,F,ck,_⟩ := ctx.coordinate ky
  obtain ⟨m,c,l,r,fix⟩ := good _ kh _ jk s _ _ _ _ cj ck
  have row := ctx.up.row kh ck
  have em := row.map cj l
  obtain ⟨f,p,xy⟩ := ctx.lift jx ky jk
  obtain ⟨_,_,_,q,_,cases⟩ := row.step s cj
  rcases cases _ l with eq|⟨_,left⟩
  · rcases cases _ p with e|⟨_,left⟩
    · have turn := e.trans (eq.symm em (row.map cj q) (ctx.up.ord jh cj))
      exact ctx.read_right ln ij jx ky xa (ctx.bound _ jh _ _ cj)
        (ctx.bound _ kh _ _ ck) pos l (turn.1 _ _ (.inr xa) xy) em r fix
    exact (ctx.not_fixed ij jx ky p xy (left.2.1.2.1 _ xa)).elim
  exact (r.not_left em Z left).elim

end FirstDrop

end InfinitaryCombinatorics.Jensen.MorassTwo
