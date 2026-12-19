import MorassProducts

/-! # No additional straightening obligation at successor levels

For a point whose image remains in the old level, use the identity.
Above the old level only the second map can contribute to coverage,
so it has no gaps there.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

namespace Stage
variable (ctx : Stage Z D h)
include ctx

theoremₛ final_cover (jh : M.mem j h) (s : M.SuccessorOf j k)
    (p : Pt_d D j y) : ∃ f x, Map_d D k j f ∧ Rd_entry_d x y f := by
  obtain ⟨x,_,m,e⟩ := ctx.reaches jh k s.predecessor_mem y p
  exact ⟨_,x,m,e⟩

theoremₛ straighten_last (jh : M.mem j h) (s : M.SuccessorOf j k) (e : Edge_d D k x j z) :
    ∃ f, Map_d D k j f ∧ Rd_entry_d x z f ∧ Straight_d f z := by
  have kj := s.predecessor_mem
  have kh := ctx.down jh kj
  obtain ⟨u,B,b⟩ := ctx.cell kh
  obtain ⟨w,A,c⟩ := ctx.cell jh
  have o := (ctx.row kh b).1
  have wo := (ctx.row jh c).1
  obtain ⟨f,g,mf,fix,mg,_,cases⟩ := (ctx.row jh c).fork s b
  have a := (ctx.row jh c).map kj b mf
  have ff : Map_d D k j f := ⟨kj,_,_,c,mf⟩
  by_cases zu : M.mem z u
  · have xz := ctx.uniq jh e ⟨_,ff,fix _ zu⟩
    exact ⟨f,ff,xz.symm ▸ fix _ zu,fix.straight a o z⟩
  have second {p y t} (mp : Map_d D k j p) (ty : Rd_entry_d t y p)
      (n : ¬ M.mem y u) : p = g := by
    rcases cases _ (ctx.entry jh c mp) with rfl|l
    · have tu := (a.fn.bound_l ty).1
      exact (n (a.eq (fix _ tu) ty ▸ tu)).elim
    exact l
  obtain ⟨_,m,r⟩ := e
  obtain rfl := second m r zu
  refine ⟨_,m,r,?_⟩
  intro t l y tl zy yl
  have lw := ((ctx.row jh c).map kj b mg).fn.bound_l tl
  obtain ⟨p,d,mp,dy⟩ := ctx.final_cover jh s
    ⟨w,A,c,wo.transitive _ lw.2 _ yl⟩
  obtain rfl := second mp dy (fun yu => zu (o.transitive _ yu _ zy))
  exact ⟨d,dy⟩

theoremₛ straighten_at (jh : M.mem j h) (s : M.SuccessorOf j k)
    (past : Straighten_d D j) (e : Edge_d D i x j z) :
    ∃ f, Map_d D i j f ∧ Rd_entry_d x z f ∧ Straight_d f z := by
  rcases pred_cases Z s e.lt with rfl|ik
  · exact ctx.straighten_last jh s e
  have kj := s.predecessor_mem
  have kh := ctx.down jh kj
  obtain ⟨y,l,r⟩ := ctx.chain jh ik kj e
  obtain ⟨a,ma,xy,sa⟩ := past _ kj _ _ _ l
  obtain ⟨b,mb,yz,sb⟩ := ctx.straighten_last jh s r
  obtain ⟨c,mc,p⟩ := ctx.compose jh ma mb
  obtain ⟨_,_,u⟩ := ctx.cell (ctx.down kh ik)
  obtain ⟨_,_,v⟩ := ctx.cell kh
  obtain ⟨_,_,w⟩ := ctx.cell jh
  exact ⟨c,mc,p _ _ _ xy yz,sa.comp sb (ctx.arrow kh u v ma).fn
    (ctx.arrow jh v w mb) (ctx.arrow jh u w mc).fn p yz⟩

theoremₛ straighten_succ (sj : M.SuccessorOf h j) (s : M.SuccessorOf j k)
    (past : Straighten_d D j) : Straighten_d D h := by
  intro l lh i x z e
  rcases pred_cases Z sj lh with rfl|lj
  · exact ctx.straighten_at lh s past e
  exact past _ lj _ _ _ e

end Stage

end InfinitaryCombinatorics.Jensen.Morass
