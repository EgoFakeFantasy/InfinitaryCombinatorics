import MorassLastMark

/-! # Straightening an arrow into an enumerated row

A shadow of a path t at row j describes a point in the limit. If all
paths strictly between the starting path and t are visible at j as
well, straightness of an old arrow survives enumeration.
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

theoremₛ Limit.shadow_lt (ctx : Limit Z D h)
    (hp : Path_d D h p) (hr : Path_d D h r) (hq : Path_d D h q)
    (a : Shadow_d D p q j x) (b : Shadow_d D r q j y) (pr : Below_d D p r) :
    M.mem x y := by
  obtain ⟨_,_,c,xu⟩ := hp.point a.entry
  have jh := hp.idx a.entry
  rcases (ctx.row jh c).1.compare_eq_l Z.1 xu (ctx.point jh c (hr.point b.entry)) with e|l|l
  · subst y
    exact (hp.ne pr Z (ctx.shadow_unique hp hr hq a b)).elim
  · exact l
  exact (ctx.asymm hp hr pr (ctx.shadow_order hr hp hq b a l).below).elim

/-- Visibility is only required in the open intervals used by the arrow.
The endpoint of the reference path need not be a continuous image. -/
def ClearAbove (D h q p j a : M.Domain) : Prop :=
  ∀ {r t b}, Path_d D h r → Path_d D h t → Ray_d D t q j b a →
    Below_d D p r → Below_d D r t → ∃ c, Shadow_d D r q j c

theoremₛ View_d.straight (view : View_d D h P T w i f j q g)
    (ctx : Numbered Z D h P T w) (py : Rd_entry_d p y T)
    (ja : Rd_entry_d j a q) (s : Shadow_d D p q j z)
    (lt : ∀ u v, Rd_entry_d u v g → M.mem v a) (straight : Straight_d g z)
    (clear : ClearAbove D h q p j a) : Straight_d f y := by
  intro x b l xb yl lb
  obtain ⟨v,t,xv,d,tb⟩ := view.read xb
  obtain ⟨r,mr,rl⟩ := ctx.preimage (ctx.wo.transitive _ (ctx.level tb) _ lb)
  have hp := ctx.path (ctx.member py)
  have hr := ctx.path mr
  have ht := ctx.path (ctx.member tb)
  have hq := ctx.path view.mq
  have pr := (ctx.order py rl).mpr yl
  have rt := (ctx.order rl tb).mpr lb
  have ne : t ≠ q := by
    rintro rfl
    exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (hq.eq d.entry ja ▸ lt _ _ xv)
  obtain ⟨c,m⟩ := clear hr ht (d.toRay hq ja ne) pr rt
  have zc := ctx.shadow_lt hp hr hq s m pr
  have cv := ctx.shadow_lt hr ht hq m d rt
  obtain ⟨u,uc⟩ := straight _ _ _ xv zc cv
  exact ⟨u,view.val ctx ⟨c,r,uc,m,rl⟩⟩

def StraightRoom (D h P : M.Domain) : Prop :=
  ∀ {p i x}, M.mem p P → Rd_entry_d i x p →
    ∃ j q a z g, M.mem q P ∧ Rd_entry_d j a q ∧ Shadow_d D p q j z ∧
      Map_d D i j g ∧ Rd_entry_d x z g ∧ (∀ u v, Rd_entry_d u v g → M.mem v a) ∧
      Straight_d g z ∧ ClearAbove D h q p j a

theoremₛ Numbered.straight_gate (ctx : Numbered Z D h P T w)
    (room : StraightRoom D h P) (ix : Rd_entry_d i x p) (py : Rd_entry_d p y T) :
    ∃ f, Gate_d D h P T w i f ∧ Rd_entry_d x y f ∧ Straight_d f y := by
  obtain ⟨j,q,a,z,g,mq,ja,s,m,xz,lt,st,clear⟩ := room (ctx.member py) ix
  obtain ⟨f,v⟩ := ctx.read_map mq ja m fun t b e => .inr (lt t b e)
  exact ⟨f,v.gate,v.val ctx ⟨_,p,xz,s,py⟩,v.straight ctx py ja s lt st clear⟩

end InfinitaryCombinatorics.Jensen.Morass
