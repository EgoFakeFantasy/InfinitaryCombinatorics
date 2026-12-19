import MorassTerminalSystem

/-! # Reading the initial segment through a terminal label

Restrict the inverse collapse to the successor of the image of β.
This keeps β itself and enumerates exactly the hull points at or
below β, in increasing order. The domain is strictly below κ.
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

set_predicate OrdinalChart_d / ordinalChart_m (θ κ β X u F) in M :=
  ⟪u ∈ κ ∧ Arrow_d(u,θ,F) ∧
    ∀ t, (∃ x, rd_entry0_sat_l(x,t,F)) ↔ t ∈ X ∧ (Same_d(t,β) ∨ t ∈ β)⟫

theoremₛ ordinal_chart (base : Base Z ω κ) (o : M.IsOrdinal θ) (bt : M.mem β θ)
    (bx : M.mem β X) (iso : Mc_iso_d X V j) (tr : M.TransitiveSet V)
    (small : Few_d (pairs Z) κ V) :
    ∃ u F, OrdinalChart_d θ κ β X u F ∧
      ∀ x t, Rd_entry_d x t F → Rd_entry_d t x j := by
  let I := pairs Z
  obtain ⟨b,bv,e⟩ := iso.function.2.1 β bx
  have bo := Transitions.ordinal_image (ZF.modelsKP Z) iso tr e (o.mem bt)
  obtain ⟨u,uo,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) bo
  have uv : M.MemberSubset u V := by
    intro x xu
    rcases pred_cases Z s xu with rfl|xb
    · exact bv
    exact tr b bv _ xb
  have bound {x t} (xu : M.mem x u) (tx : Rd_entry_d t x j) :
      t = β ∨ M.mem t β := by
    rcases pred_cases Z s xu with rfl|xb
    · exact .inl (iso.injective _ _ _ tx e)
    exact .inr ((iso.member _ _ _ _ tx e).mpr xb)
  obtainₛ F, fn, val := ⟪x ∈ u ↦ t ∈ θ | rd_entry0_sat_l(t,x,j)⟫ using I
  case total => exact fun x m => iso.onto x (uv x m)
  case unique => exact fun _ _ _ _ a c => iso.injective _ _ _ a c
  case bound =>
    intro x t m a
    rcases bound m a with rfl|l
    · exact bt
    exact o.transitive _ bt _ l
  have inv {x t} (m : Rd_entry_d x t F) := ((val _ _).mp m).2
  refine ⟨u,F,⟨(small.sub uv).below base.reg.isCardinal uo,
    ⟨fn0_of_function_l (ZF.modelsKP Z) fn,fun _ _ _ _ a c =>
      (iso.member _ _ _ _ (inv a) (inv c)).symm⟩,?_⟩,fun _ _ m => inv m⟩
  intro t
  constructor
  · rintro ⟨x,m⟩
    exact ⟨(iso.function.bound_l (inv m)).1,bound ((val _ _).mp m).1 (inv m)⟩
  rintro ⟨tx,rfl|l⟩
  · exact ⟨_,(val _ _).mpr ⟨s.predecessor_mem,e⟩⟩
  obtain ⟨x,_,a⟩ := iso.function.2.1 _ tx
  exact ⟨x,(val _ _).mpr ⟨uo.transitive _ s.predecessor_mem _ ((iso.member _ _ _ _ a e).mp l),a⟩⟩

end InfinitaryCombinatorics.Jensen.Morass
