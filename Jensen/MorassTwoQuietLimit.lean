import MorassTwoQuietStep

/-! # Reading through a limit of any cofinality

Catch the floor and an arbitrary challenge in one refinement. The
refinement may depend on the challenge. Injectivity of the fixed image
arrow, not a coherent choice of refinements, identifies the two readings.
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


namespace ReadingStart
variable (ctx : ReadingStart Z D N U V H L z p B t w i a A d x f s u)
include ctx

theoremₛ answer (lim : M.IsLimitOrdinal k)
    (prev : ∀ j, M.mem j k → M.mem i j → ReadsThrough_d D U p B i a d x f j)
    (ky : Rd_entry_d k y p) (l : Leg_d U i k m)
    (q : SquareLeg_d D a m d x b y f g) (floor : RowFloor_d B k v)
    (hl : Label_d D y h) :
    ∃ r, Rd_entry_d r v g ∧
      (M.mem h v → ¬ ∀ e, M.mem e r → ∀ o, Rd_entry_d e o g → M.mem o h) := by
  have kh := ctx.path.idx ky
  obtain ⟨c,C,ck,yc⟩ := ctx.coordinate ky
  have row : LimitRow Z D U H k c C := ⟨ctx.up,ctx.ord,kh,lim,ck⟩
  obtain ⟨j,a',A',r,n,cj,ij,jk,tr,hv,hh⟩ := row.catch_two ctx.cell l (.inr yc)
    (.inr yc) (ctx.label floor.1 ky) hl
  obtain ⟨_,_,_,left,right⟩ := tr.split_leg q
  have jx := ctx.middle ctx.ix ky ctx.cell cj tr.first left.2.2.2.1 jk right.2.2.2.1
  obtain ⟨_,old,uv⟩ := ctx.hit_floor jx ky cj ck jk right.2.2.2.1 floor hv
  obtain ⟨_,cut⟩ := prev _ jk.1 ij.1 _ _ _ _ _ jx ij left old
  have frame := ctx.frame kh cj ck jk
  have sl := (ctx.low.bounds (ctx.inside jx) right.2.1 cut.1).1
  have da : Le_d _ _ := .inr (frame.old right)
  obtain ⟨e,_,se,_⟩ := frame.em.fn.point da right.2.2.1 sl
  have ev := frame.lift_point right cut.1 se uv
  refine ⟨e,ev,?_⟩
  intro hv' prior
  obtain ⟨_,al,ae,gap⟩ := frame.pull_gap right ev hv' prior
    ⟨_,_,da,sl,right.2.2.1,se⟩ hh
  obtain rfl := frame.point_inj da al sl ae se
  exact cut.2 gap

theoremₛ through_limit (lim : M.IsLimitOrdinal k)
    (prev : ∀ j, M.mem j k → M.mem i j → ReadsThrough_d D U p B i a d x f j) :
    ReadsThrough_d D U p B i a d x f k := by
  intro m b y g v ky l q floor
  have vl := ctx.label floor.1 ky
  obtain ⟨r,rv,_⟩ := ctx.answer lim prev ky l q floor vl
  refine ⟨r,rv,?_⟩
  rintro ⟨v',rv',h,hv',prior⟩
  obtain ⟨_,_,ck⟩ := ctx.up.1.cell (ctx.path.idx ky)
  have leg := (ctx.frame (ctx.path.idx ky) ctx.cell ck l).image q
  have yn := ctx.inside ky
  obtain rfl := ctx.low.value yn leg rv' rv
  obtain ⟨_,_,cy,vt⟩ := vl
  have hl : Label_d D y h := ⟨_,_,cy,(ctx.low.row yn cy).1.transitive _ vt _ hv'⟩
  obtain ⟨e,ev,no⟩ := ctx.answer lim prev ky l q floor hl
  have bn := ctx.low.down yn leg.1
  obtain ⟨_,_,cb⟩ := ctx.low.cell bn
  obtain rfl := (ctx.low.arrow yn cb cy leg).inj Z (ctx.low.row bn cb).1 ev rv
  exact no hv' prior

theoremₛ through (ik : M.mem i k) (kh : M.mem k H) :
    ReadsThrough_d D U p B i a d x f k := by
  obtainₛ X, read := ⟪j ∈ H | i ∈ j ∧ ¬ ReadsThrough_d(D,U,p,B,i,a,d,x,f,j)⟫
  apply Classical.byContradiction
  intro no
  obtain ⟨j,h,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨k,(read _).mpr ⟨kh,ik,no⟩⟩
  obtain ⟨jh,ij,bad⟩ := (read _).mp h
  have prev : ∀ l, M.mem l j → M.mem i l → ReadsThrough_d D U p B i a d x f l :=
    fun _ lj il => Classical.byContradiction fun n =>
      min _ ((read _).mpr ⟨ctx.ord.transitive _ jh _ lj,il,n⟩) lj
  rcases limit_or_next Z (ctx.ord.mem jh) ij with lim|⟨l,suc⟩
  · exact bad (ctx.through_limit lim prev)
  exact bad (ctx.through_next suc prev)

end ReadingStart

end InfinitaryCombinatorics.Jensen.MorassTwo
