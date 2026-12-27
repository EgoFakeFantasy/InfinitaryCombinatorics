import MorassTwoActivation

/-! # Exact visibility of a cut along the clock

The witness is independent of which arrow is used. Up to the
previous stage no incoming arrow reads both values. At and after
first appearance every arrow through the old mark reads both.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

theoremₛ JointAt_d.by_level (both : JointAt_d F i ξ z y)
    (st : Stage Z F N) (ξn : M.mem ξ N) (ij : Le_d i j) (jξ : M.mem j ξ) :
    JointAt_d F j ξ z y := by
  rcases ij with rfl|l
  · exact both
  exact both.later st ξn l jξ

theoremₛ BirthCut_d.visible (cut : BirthCut_d C κ F ξ p j y z) (ctx : Timing Z κ γ F N ξ q)
    (ok : M.IsOrdinal κ) (plan : TerminalPlan_d κ θ γ Γ C)
    (clock : SlotClock_d C κ F ξ q p) (jy : Rd_entry_d j y q)
    (ha : Rd_entry_d h a p) :
    JointAt_d F a ξ z y ↔ InPlan_d C κ h j := by
  have hk := (clock.1.fn.bound_l ha).1
  have aξ := (clock.1.fn.bound_l ha).2
  rcases cut with ⟨rfl,all⟩|⟨i,k,b,first,s,e,c⟩
  · obtain ⟨_,_,m,v⟩ := ctx.st.reaches ctx.ξn _ aξ _ (ctx.point jy)
    exact ⟨fun _ => all _ hk,fun _ => ⟨_,_,_,m,v,v⟩⟩
  obtain ⟨_,v⟩ := clock.1.get first.1.index
  have joined := clock.2.2.2.2 _ _ _ _ s e v _ _ _ first.1 jy c
  rcases ok.compare_eq_l Z.1 first.1.index hk with rfl|ih|hi
  · obtain rfl := clock.1.eq v ha
    exact ⟨fun _ => first.1,fun _ => joined⟩
  · exact ⟨fun _ => first.1.later plan ih hk,fun _ =>
      joined.later ctx.st ctx.ξn ((clock.1.strict v ha).mp ih) aξ⟩
  have ab : Le_d a b := by
    rcases pred_cases Z s hi with rfl|l
    · exact .inl (clock.1.eq ha e)
    exact .inr ((clock.1.strict ha e).mp l)
  exact ⟨fun both => (c.missed Z (both.by_level ctx.st ctx.ξn ab
    (clock.1.fn.bound_l e).2)).elim,fun now => (first.2 _ hi now).elim⟩

theoremₛ BirthCut_d.original (cut : BirthCut_d C κ F ξ p j y z)
    (ctx : Timing Z κ γ F N ξ q) (clock : SlotClock_d C κ F ξ q p)
    (jy : Rd_entry_d j y q) :
    JointAt_d F κ ξ z y ↔ z = y := by
  rcases cut with ⟨rfl,_⟩|⟨_,_,_,_,_,e,c⟩
  · obtain ⟨_,_,m,v⟩ := ctx.st.reaches ctx.ξn _ ctx.kξ _ (ctx.point jy)
    exact ⟨fun _ => rfl,fun _ => ⟨_,_,_,m,v,v⟩⟩
  refine ⟨fun both => (c.missed Z (both.later ctx.st ctx.ξn
    (clock.2.1 _ _ e) (clock.1.fn.bound_l e).2)).elim,?_⟩
  rintro rfl
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ c.1).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
