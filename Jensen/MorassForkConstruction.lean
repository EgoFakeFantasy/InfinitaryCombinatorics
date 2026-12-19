import MorassStraight
import YesMetaZFC.SetTheory.Ord.GapReindex

/-! # Building the two maps of an immediate successor

Restrict the canonical shift of κ omitting [d,u) to u. Its value
at u is the exact next width, so no cardinal estimate on ordinal
addition is required.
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

structure Split (M : Structure.{u}) (d u w f s : M.Domain) : Prop where
  cut : M.mem d u
  ord : M.IsOrdinal w
  larger : M.mem u w
  first : Arrow_d u w f
  fixed : Fixed_d u f
  second : Arrow_d u w s
  low : Fixed_d d s
  jump : Rd_entry_d d u s
  onto : ∀ y, M.mem y w → ¬ M.mem y u → ∃ x, Rd_entry_d x y s

theoremₛ identity_map (Z : M.Models ZF) (o : M.IsOrdinal w) (uw : M.mem u w) :
    ∃ f, Arrow_d u w f ∧ Fixed_d u f := by
  let I := pairs Z
  obtainₛ f, fn, read := ⟪x ∈ u ↦ y ∈ w | Same_d(x,y)⟫ using I
  case total => exact fun x _ => ⟨x,rfl⟩
  case unique => exact fun _ _ _ _ a b => a.symm.trans b
  case bound =>
    rintro _ _ m rfl
    exact o.transitive _ uw _ m
  refine ⟨f,⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩,fun _ m => (read _ _).mpr ⟨m,rfl⟩⟩
  intro x y a b xa yb
  obtain rfl := ((read _ _).mp xa).2
  obtain rfl := ((read _ _).mp yb).2
  exact Iff.rfl

theoremₛ Base.split (base : Base Z ω κ) (uk : M.mem u κ) (du : M.mem d u) :
    ∃ w, M.mem w κ ∧ ∃ f s, Split M d u w f s := by
  let I := pairs Z
  obtain ⟨l,_,next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) base.ord
  obtain ⟨g,_,_,shift,_⟩ := ot_gap_reindex_l I Z base.reg du uk next
  have fn := shift.map_l I
  obtain ⟨w,wk,uw⟩ := fn.2.2 _ uk
  have wo := base.ord.mem wk
  have lt := (shift.order_l I (shift.move_l I) uw).mp du
  obtain ⟨f,a,b⟩ := identity_map Z wo lt
  obtainₛ s, sf, read := ⟪x ∈ u ↦ y ∈ w | rd_entry0_sat_l(x,y,g)⟫ using I
  case total =>
    intro x xu
    obtain ⟨_,_,e⟩ := fn.2.2 x (base.ord.transitive _ uk _ xu)
    exact ⟨_,e⟩
  case unique => exact fun _ _ _ _ p q => fn.1.2 _ _ _ p q
  case bound => exact fun _ _ m e => (shift.order_l I e uw).mp m
  refine ⟨w,wk,f,s,du,wo,lt,a,b,⟨fn0_of_function_l (ZF.modelsKP Z) sf,?_⟩,?_,
    (read _ _).mpr ⟨du,shift.move_l I⟩,?_⟩
  · intro x y z t xz yt
    exact shift.order_l I ((read _ _).mp xz).2 ((read _ _).mp yt).2
  · intro x xd
    exact (read _ _).mpr ⟨(base.ord.mem uk).transitive _ du _ xd,shift.fix_l I xd⟩
  intro y yw yu
  rcases wo.compare_eq_l Z.1 yw lt with rfl|m|m
  · exact ⟨_,(read _ _).mpr ⟨du,shift.move_l I⟩⟩
  · exact (yu m).elim
  obtain ⟨x,e⟩ := shift.onto_l I (base.ord.transitive _ wk _ yw) m
  exact ⟨x,(read _ _).mpr ⟨(shift.order_l I e uw).mpr yw,e⟩⟩

end InfinitaryCombinatorics.Jensen.Morass
