import MorassUniformStage

/-! # How many cuts are requested by a finite set?

The support stock is sparse. For a finite parameter set only
countably many instructions can be active. Each has a unique
predecessor cut and the empty cut adds at most one request.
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

theoremₛ SparseBasis.requests (src : SparseBasis Z ω U B W s) (base : Base Z ω κ)
    (fin : Finite_d (pairs Z) ω q) :
    ∃ A, Few_d (pairs Z) κ A ∧ ∀ r, M.mem r A ↔ RequestedCut_d W s r q := by
  obtainₛ J, read := ⟪e ∈ s | On_d(e,q)⟫
  have sj : Few_d (pairs Z) κ J := ⟨ω,base.wk,src.sparseTop.active base.choice base.hw
    src.top (ZF.finite_countable_l (pairs Z) Z base.hw fin) read⟩
  obtainₛ P, pow := ⟪𝒫(s)⟫
  obtainₛ R, cuts := ⟪r ∈ P | ∃ e ∈ J, Pred_d(W,s,e,r)⟫
  have small : Few_d (pairs Z) κ R := by
    let I := pairs Z
    obtainₛ F, fn, val := ⟪e ∈ J ↦ r ∈ R | Pred_d(W,s,e,r)⟫ using I
    case total => exact fun e _ => pred_ex Z W s e
    case unique =>
      intro e _ x y f g
      exact Z.1.eq_of_same_members x y fun t => (f t).trans (g t).symm
    case bound =>
      intro e r ej p
      exact (cuts _).mpr ⟨(pow r).mpr (fun x u => ((p x).mp u).1),e,ej,p⟩
    have onto : M.IsSetSurjectiveOnto I F J R := by
      intro r m
      obtain ⟨_,e,n,p⟩ := (cuts _).mp m
      exact ⟨e,n,(val _ _).mpr ⟨n,p⟩⟩
    exact sj.subsize (ZFC.surjection_bound_l I base.choice fn onto)
  obtainₛ D, emp := ⟪r ∈ P | Formula.satisfies_isEmpty_iff(r)⟫
  have empty : Few_d (pairs Z) κ D := by
    apply base.one
    intro x y ax ay
    exact Z.1.eq_of_same_members x y fun t =>
      ⟨fun m => (((emp x).mp ax).2 t m).elim,fun m => (((emp y).mp ay).2 t m).elim⟩
  obtainₛ A, un := ⟪D ∪ R⟫
  refine ⟨A,base.union empty small un,?_⟩
  intro r
  rw [un r,emp r,cuts r]
  constructor
  · rintro (⟨_,e⟩|⟨_,a,m,p⟩)
    · exact .inl e
    exact .inr ⟨a,((read _).mp m).1,((read _).mp m).2,p⟩
  rintro (e|⟨a,n,m,p⟩)
  · exact .inl ⟨(pow _).mpr (fun x u => (e x u).elim),e⟩
  exact .inr ⟨(pow _).mpr (fun x u => ((p x).mp u).1),a,(read _).mpr ⟨n,m⟩,p⟩

end InfinitaryCombinatorics.Jensen.Morass
