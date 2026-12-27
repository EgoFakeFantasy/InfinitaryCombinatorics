import MorassTwoCapShift

/-! # Left and right embeddings at a successor

Below a cut all three actions are fixed. On the shifted tail,
pull the endpoint label back through the ordinary shift. Order
reflection places that preimage in the required closed interval.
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

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

namespace Capped
variable (lift₀ : Capped Z D H a b f t m)
include lift₀

theoremₛ fixed (ca : Le_d c a) (fix : Fixed_d c f) : FixedBelow_d D c m := by
  refine ⟨fun _ l => (lift₀.below (ca.below lift₀.oa l)).mpr (fix _ l),?_,?_⟩
  · intro i ic x p
    have ia := ca.below lift₀.oa ic
    have xi := (lift₀.rows.label (lift₀.rows.ord.transitive _ lift₀.src _ ia)).mp p
    exact (lift₀.point_below ia p).mpr (fix _ (xi.inside (ca.ord lift₀.oa) ic))
  intro j jc i e l
  have ja := ca.below lift₀.oa jc
  obtain ⟨ij,z,_,zj,d⟩ := (lift₀.rows.arrow (lift₀.rows.ord.transitive _ lift₀.src _ ja)).mp l
  have oc := ca.ord lift₀.oa
  exact (lift₀.read (.inr ja) l d (fix _ (oc.transitive _ jc _ ij))
    (.inl (fix _ (zj.inside oc jc)))).mpr d

theoremₛ first (ca : Le_d c a) (fix : Fixed_d c f) (u₀ : CapValue_d a f t c v)
    (d : Tip_d c v e) : First_d D c e m := by
  intro x y l p
  apply (lift₀.point ca l).mpr
  rcases (d.2 _ _).mp p with ⟨xc,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (fix _ xc)
  exact u₀

theoremₛ left (fix : Fixed_d a f) (leg : Leg_d D a b e) (d : Tip_d a t e) :
    Left_d D a b e m :=
  ⟨leg,lift₀.fixed (.inl rfl) fix,lift₀.first (.inl rfl) fix .top d⟩

theoremₛ left_leg (fix : Fixed_d a f) (ab : M.mem a b) : ∃ e, Left_d D a b e m := by
  have at' := lift₀.cap.fixed_bound fix Z lift₀.oa lift₀.ob
  have tb := lift₀.cap.2.1
  obtain ⟨_,d⟩ := tip Z lift₀.rows.ord lift₀.src (tb.inside lift₀.rows.ord lift₀.dst)
  exact ⟨_,lift₀.left fix ((lift₀.rows.arrow lift₀.dst).mpr ⟨ab,t,at',tb,d⟩) d⟩

theoremₛ right (shift : Shift M c a b f) : Right_d D a b c m := by
  have tb := shift.last Z lift₀.cap
  subst t
  have ca : Le_d c a := .inr shift.ca
  have cn := ca.inside lift₀.rows.ord lift₀.src
  obtain ⟨_,d⟩ := tip Z lift₀.rows.ord cn lift₀.src
  have l := (lift₀.rows.arrow lift₀.src).mpr ⟨shift.ca,a,ca,.inl rfl,d⟩
  refine ⟨shift.ca,lift₀.fixed ca shift.fix,⟨(lift₀.below shift.ca).mpr (shift.start Z),?_⟩,
    ⟨_,l,lift₀.first ca shift.fix (.inl (shift.start Z)) d⟩,?_⟩
  · intro y ay yb
    obtain ⟨x,cx,xa,p⟩ := shift.preimage Z ay yb
    exact ⟨x,cx,xa,(lift₀.level xa).mpr p⟩
  intro i j u v q ci ij ja iu jv leg
  have ia := ja.below lift₀.oa ij
  have p := (lift₀.below ia).mp iu
  have r := (lift₀.level ja).mp jv
  have vb := lift₀.full.bound r
  obtain ⟨_,z,uz,zv,d'⟩ := (lift₀.rows.arrow (vb.inside lift₀.rows.ord lift₀.dst)).mp leg
  have au := lift₀.full.mono Z lift₀.oa (.inl (shift.start Z)) (.inl p) ci
  have zb := zv.trans vb lift₀.ob
  obtain ⟨x,_,xa,xz⟩ := shift.preimage Z (au.trans uz (zb.ord lift₀.ob)) zb
  have ix := lift₀.full.reflect_le Z lift₀.oa lift₀.ob (.inl p) xz uz
  have xj := lift₀.full.reflect_le Z lift₀.oa lift₀.ob xz r zv
  obtain ⟨_,h⟩ := tip Z lift₀.rows.ord (lift₀.rows.ord.transitive _ lift₀.src _ ia)
    (xa.inside lift₀.rows.ord lift₀.src)
  have leg' := (lift₀.rows.arrow (ja.inside lift₀.rows.ord lift₀.src)).mpr ⟨ij,x,ix,xj,h⟩
  exact ⟨_,leg',(lift₀.read ja leg' h p xz).mpr d'⟩

end Capped

theoremₛ CapRows.step (ctx : CapRows Z D N U V H W K) (jh : M.mem j H)
    (s : M.SuccessorOf j i) (ci : Cell_d V i a A) (cj : Cell_d V j b B) :
    Amalgamation_d D U i j a b := by
  obtain ⟨_,idx⟩ := split_index ctx.st jh s ci
  obtain ⟨f,g,br⟩ := idx.branches ctx.st jh s ci cj
  have af := ctx.st.arrow jh ci cj br.left
  have right := br.shift
  constructor
  · intro e l
    obtain ⟨_,_,at',tb,d⟩ := (ctx.rows.arrow (ctx.bound _ jh _ _ cj)).mp l
    obtain ⟨_,p,r⟩ := ctx.put jh ci cj br.left (cap_fixed af br.fix right.ob at' tb)
    exact ⟨_,p,r.left br.fix l d⟩
  obtain ⟨_,q,r⟩ := ctx.put_full jh ci cj br.right
  refine ⟨_,_,q,r.right right,?_⟩
  intro m p
  obtain ⟨f',t,l,h⟩ := ctx.read jh ci cj p
  rcases br.only _ l with eq|eq
  · subst f'
    exact .inr (h.left_leg br.fix right.ab)
  subst f'
  have tb := right.last Z h.cap
  subst t
  exact .inl (h.equal r)

end InfinitaryCombinatorics.Jensen.MorassTwo
