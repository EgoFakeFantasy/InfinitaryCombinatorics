import MorassTwoGapTrace
import MorassTwoMatchStep

/-! # Moving one prescribed input of a lower arrow

Compose with the moving branch of a fork at the chosen image.
The old values below the input are unchanged, that input goes to
the old width, and the gap set is exactly the old set with the input
inserted. The old arrow need not have an interval as its range.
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


set_predicate Pushed_d / morassTwoPushed_m (s t q u) in M :=
  ⟪rd_entry0_sat_l(q,u,t) ∧
    (∀ x ∈ q, ∀ y, rd_entry0_sat_l(x,y,s) → rd_entry0_sat_l(x,y,t)) ∧
    (∀ x y, rd_entry0_sat_l(x,y,t) → (y ∈ u ↔ x ∈ q)) ∧
    ∀ x, ArrowGap_d(t,x) ↔ ArrowGap_d(s,x) ∨ Same_d(x,q)⟫

theoremₛ Shift.first_value (sh : Shift M p u v f) (Z : M.Models ZF) :
    Rd_entry_d p u f := by
  obtain ⟨x,xu⟩ := sh.onto u sh.ab (KP.mem_irrefl_d (ZF.modelsKP Z) u)
  rcases sh.oa.compare_eq_l Z.1 (sh.arr.fn.bound_l xu).1 sh.ca with rfl|xp|px
  · exact xu
  · have xmem := sh.oa.transitive _ sh.ca _ xp
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (sh.arr.eq (sh.fix _ xp) xu ▸ xmem)).elim
  obtain ⟨_,e,out⟩ := sh.move
  exact (out ((sh.arr.strict e xu).mp px)).elim

theoremₛ Shift.push (sh : Shift M p u v f) (Z : M.Models ZF)
    (ow : M.IsOrdinal w) (a₀ : Arrow_d w u s) (a₁ : Arrow_d w v t)
    (qp : Rd_entry_d q p s) (pr : Product_d s f t) : Pushed_d s t q u := by
  have qu := pr _ _ _ qp (sh.first_value Z)
  refine ⟨qu,?_,fun _ _ xy => (a₁.strict xy qu).symm,?_⟩
  · intro x xq y xy
    exact pr _ _ _ xy (sh.fix _ ((a₀.strict xy qp).mp xq))
  intro x
  constructor
  · intro gap
    obtain ⟨_,xy,_⟩ := id gap
    obtain ⟨_,xz⟩ := a₀.get (a₁.fn.bound_l xy).1
    rcases gap.factors Z a₀ sh.arr a₁ sh.ob pr xz with r|r
    · exact .inl r
    obtain rfl := (sh.gap_iff Z).mp r
    exact .inr (a₀.inj Z ow xz qp)
  rintro (gap|rfl)
  · exact gap.lift_first a₀ sh.arr a₁ sh.oa pr
  exact ((sh.gap_iff Z).mpr rfl).lift_last a₀ sh.arr a₁ pr qp

theoremₛ Shift.straight_push (sh : Shift M p u v f) (Z : M.Models ZF)
    (a₀ : Arrow_d w u s) (a₁ : Arrow_d w v t)
    (pr : Product_d s f t) (straight : Straight_d s p) : Straight_d t u := by
  intro x b y xb uy yb
  have yv := sh.ob.transitive _ (a₁.fn.bound_l xb).2 _ yb
  obtain ⟨r,ry⟩ := sh.onto y yv fun yu =>
    KP.mem_irrefl_d (ZF.modelsKP Z) u (sh.oa.transitive _ yu _ uy)
  obtain ⟨_,xz⟩ := a₀.get (a₁.fn.bound_l xb).1
  obtain ⟨_,zb⟩ := sh.arr.get (a₀.fn.bound_l xz).2
  obtain rfl := a₁.eq xb (pr _ _ _ xz zb)
  obtain ⟨_,ar⟩ := straight _ _ _ xz ((sh.arr.strict (sh.first_value Z) ry).mpr uy)
    ((sh.arr.strict ry zb).mpr yb)
  exact ⟨_,pr _ _ _ ar ry⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
