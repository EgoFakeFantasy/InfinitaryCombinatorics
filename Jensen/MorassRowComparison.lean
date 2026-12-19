import MorassOrdinalRows

/-! # Factoring a terminal chart through a later occurrence of its label

The transition is defined everywhere on the earlier ordinal and
is the unique map commuting with the two labellings.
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

set_predicate Coincide_d / coincide_m (F H x y) in M :=
  ⟪∃ t, rd_entry0_sat_l(x,t,F) ∧ rd_entry0_sat_l(y,t,H)⟫

theoremₛ LabelRow_d.arrow (r : LabelRow_d θ κ U B E G α i u F) :
    M.mem u κ ∧ Arrow_d u θ F := by
  obtain ⟨_,_,_,c,_⟩ := r
  exact ⟨c.1,c.2.1⟩

/-- Factor precisely the inputs in s. Neither the target nor the
source needs to be cut down to a new graph. -/
theoremₛ factor_on (Z : M.Models ZF) (src : Arrow_d u θ F) (dst : Arrow_d v θ H)
    (vo : M.IsOrdinal v) (hit : ∀ x, M.mem x s → ∃ z, Coincide_d F H x z) :
    ∃ f, Arrow_d s v f ∧ Product_d f H F ∧
      ∀ g, Arrow_d s v g → Product_d g H F → f = g := by
  let I := pairs Z
  obtainₛ f, fn, val := ⟪x ∈ s ↦ z ∈ v | Coincide_d(F,H,x,z)⟫ using I
  case unique =>
    rintro x _ z w ⟨t,a,b⟩ ⟨p,c,d⟩
    obtain rfl := src.eq a c
    exact dst.inj Z vo b d
  case bound =>
    rintro _ _ _ ⟨_,_,a⟩
    exact (dst.fn.bound_l a).1
  have prod : Product_d f H F := by
    intro x z t a b
    obtain ⟨_,_,e,d⟩ := (val _ _).mp a
    exact dst.eq d b ▸ e
  refine ⟨f,⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩,prod,?_⟩
  · intro x z a b e d
    obtain ⟨_,_,p,q⟩ := (val _ _).mp e
    obtain ⟨_,_,t,w⟩ := (val _ _).mp d
    exact (src.strict p t).trans (dst.strict q w).symm
  intro g arr p
  apply graph_eq Z (fn0_of_function_l (ZF.modelsKP Z) fn) arr.fn
  intro x z w xz xw
  obtain ⟨_,a⟩ := dst.get (arr.fn.bound_l xw).2
  obtain ⟨_,_,b,c⟩ := (val _ _).mp xz
  obtain rfl := src.eq b (p _ _ _ xw a)
  exact dst.inj Z vo c a

theoremₛ LabelRow_d.factor (r : LabelRow_d θ κ U B E G α i u F)
    (s : LabelRow_d θ κ U B E G β l v H) (base : Base Z ω κ)
    (o : M.IsOrdinal θ) (bt : M.mem β θ) (il : M.MemberSubset i l)
    (m : Rd_entry_d y α H) :
    ∃ f, Arrow_d u v f ∧ Product_d f H F ∧
      ∀ g, Arrow_d u v g → Product_d g H F → f = g := by
  apply factor_on Z r.arrow.2 s.arrow.2 (base.ord.mem s.arrow.1)
  intro x xu
  obtain ⟨t,e⟩ := r.arrow.2.get xu
  obtain ⟨z,d⟩ := r.includes s o bt il m e
  exact ⟨z,t,e,d⟩

end InfinitaryCombinatorics.Jensen.Morass
