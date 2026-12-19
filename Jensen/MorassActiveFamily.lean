import MorassRecoveryStage

/-! # Smallness of all active predecessor cuts

A support inside a small hull is finite. The existing estimate
for the cuts requested by each finite support then suffices.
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

theoremₛ SparseBasis.active_family (src : SparseBasis Z ω U B W s)
    (base : Base Z ω κ) (small : Few_d (pairs Z) κ X) :
    ∃ D, Few_d (pairs Z) κ D ∧ ∀ r, M.mem r D ↔ ActivePred_d W s X r := by
  let I := pairs Z
  obtain ⟨J,read,sz⟩ := base.finite_seeds small
  obtainₛ P, pow := ⟪𝒫(s)⟫
  obtainₛ D, get := ⟪r ∈ P | ActivePred_d(W,s,X,r)⟫
  have eq (r) : M.mem r D ↔ ActivePred_d W s X r :=
    ⟨fun m => ((get _).mp m).2,fun h => (get _).mpr ⟨(pow _).mpr (h.earlier src.ord).1.1,h⟩⟩
  obtainₛ T, un := ⟪J ∪ D⟫
  obtainₛ R, _rel, val := ⟪q, r ∈ T | RequestedCut_d(W,s,r,q)⟫ using I
  let ρ : Env M 1 := ⟨fun _ => R,fun _ => R⟩
  let φ : BinarySchema 1 := {code :=
    closedₛ (rd_entry0_m (.bound 1) .newest (.bound 2))}
  have link q r : φ.denote ρ q r ↔ Rd_entry_d q r R := readₛ rd_entry0_sat_l Z.1 ..
  refine ⟨D,base.cover φ ρ sz ?_ ?_,eq⟩
  · intro q qj A defA
    obtain ⟨D',bd,p⟩ := src.requests base ((read _).mp qj).2
    exact bd.sub (fun r ra => (p _).mpr
      ((val q r).mp ((link q r).mp ((defA r).mp ra).2)).2.2)
  intro r rd
  obtain ⟨e,es,⟨q,m,f,qx⟩,pred⟩ := (eq _).mp rd
  have qj := (read _).mpr ⟨qx,(src.top.read es f).2.2.1⟩
  exact ⟨q,qj,(link _ _).mpr ((val _ _).mpr ⟨(un _).mpr (.inl qj),
    (un _).mpr (.inr rd),.inr ⟨e,es,⟨q,m,f,sub_id _⟩,pred⟩⟩)⟩

end InfinitaryCombinatorics.Jensen.Morass
