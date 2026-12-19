import MorassMarkedLimit
import MorassStraight
import MorassInclusions

/-! # Canonical maps along a fixed path

Arrows meeting a point already agree before it. Above the point the
no-gap condition forces uniqueness too. Thus straight arrows along a
path form a system of commuting maps, including at limit heights.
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

set_predicate Along_d / straightAlong_m (D q i j f) in M :=
  ⟪Map_d(D,i,j,f) ∧ ∃ a b, rd_entry0_sat_l(i,a,q) ∧ rd_entry0_sat_l(j,b,q) ∧
    rd_entry0_sat_l(a,b,f) ∧ Straight_d(f,b)⟫

theoremₛ Straight_d.no_over (s : Straight_d g b)
    (ctx : Stage Z D h) (jh : M.mem j h) (mf : Map_d D i j f) (mg : Map_d D i j g)
    (xy : Rd_entry_d x y f) (xz : Rd_entry_d x z g) (by' : M.mem b y) : ¬ M.mem y z := by
  intro yz
  obtain ⟨t,ty⟩ := s _ _ _ xz by' yz
  obtain rfl := ctx.uniq jh ⟨_,mg,ty⟩ ⟨_,mf,xy⟩
  exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (ctx.value jh mg xz ty ▸ yz)

theoremₛ Stage.straight_unique (ctx : Stage Z D h) (jh : M.mem j h)
    (mf : Map_d D i j f) (mg : Map_d D i j g)
    (ab : Rd_entry_d a b f) (ab' : Rd_entry_d a b g)
    (s : Straight_d f b) (t : Straight_d g b) : f = g := by
  have ih := ctx.down jh mf.1
  obtain ⟨u,C,c⟩ := ctx.cell ih
  obtain ⟨v,B,d⟩ := ctx.cell jh
  have f₀ := ctx.arrow jh c d mf
  have g₀ := ctx.arrow jh c d mg
  apply f₀.ext Z g₀
  intro x y z xy xz
  rcases (ctx.row ih c).1.compare_eq_l Z.1 (f₀.fn.bound_l xy).1 (f₀.fn.bound_l ab).1
      with rfl|xa|ax
  · exact (f₀.eq xy ab).trans (g₀.eq ab' xz)
  · exact g₀.eq ((ctx.agree jh mf mg ab ab').2 _ xa _ xy) xz
  rcases (ctx.row jh d).1.compare_eq_l Z.1 (f₀.fn.bound_l xy).2 (g₀.fn.bound_l xz).2
      with e|yz|zy
  · exact e
  · exact (t.no_over ctx jh mf mg xy xz ((f₀.strict ab xy).mp ax) yz).elim
  exact (s.no_over ctx jh mg mf xz xy ((g₀.strict ab' xz).mp ax) zy).elim

namespace Along_d

theoremₛ map (s : Along_d D q i j f) : Map_d D i j f := s.1

theoremₛ at_path (s : Along_d D q i j f) (hq : Path_d D h q)
    (ia : Rd_entry_d i a q) (jb : Rd_entry_d j b q) : Rd_entry_d a b f ∧ Straight_d f b := by
  obtain ⟨_,_,_,i',j',d⟩ := s
  obtain rfl := hq.eq ia i'
  obtain rfl := hq.eq jb j'
  exact d

theoremₛ unique (s : Along_d D q i j f) (t : Along_d D q i j g)
    (ctx : Stage Z D h) (hq : Path_d D h q) : f = g := by
  obtain ⟨m,_,_,ia,jb,e,d⟩ := s
  obtain ⟨w,l⟩ := t.at_path hq ia jb
  exact ctx.straight_unique (hq.idx jb) m t.map e w d l

theoremₛ comp (s : Along_d D q i j f) (t : Along_d D q j k g)
    (ctx : Stage Z D h) (hq : Path_d D h q) :
    ∃ r, Along_d D q i k r ∧ Product_d f g r := by
  obtain ⟨m,a,b,ia,jb,e,d⟩ := s
  obtain ⟨n,_,c,jb',kc,l,v⟩ := t
  obtain rfl := hq.eq jb jb'
  have kh := hq.idx kc
  obtain ⟨r,mr,p⟩ := ctx.compose kh m n
  obtain ⟨_,_,A⟩ := ctx.cell (hq.idx ia)
  obtain ⟨_,_,B⟩ := ctx.cell (hq.idx jb)
  obtain ⟨_,_,C⟩ := ctx.cell kh
  exact ⟨r,⟨mr,a,c,ia,kc,p _ _ _ e l,
    d.comp v (ctx.arrow (hq.idx jb) A B m).fn (ctx.arrow kh B C n)
      (ctx.arrow kh A C mr).fn p l⟩,p⟩

end Along_d

theoremₛ Path_d.along (hq : Path_d D h q) (st : Straighten_d D h)
    (ih : M.mem i h) (jh : M.mem j h) (ij : M.mem i j) : ∃ f, Along_d D q i j f := by
  obtain ⟨b,jb⟩ := hq.get jh
  obtain ⟨a,ia⟩ := hq.get ih
  obtain ⟨f,m,e,d⟩ := st _ jh _ _ _ (hq.edge ij ia jb)
  exact ⟨f,m,_,_,ia,jb,e,d⟩

end InfinitaryCombinatorics.Jensen.Morass
