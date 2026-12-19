import MorassCutTests

/-! # From one hit to simultaneous recovery

Regularity is used three times, for bounds, for test points and
for finite parameter sets. The cut order needs no cardinal bound.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate RecoveryStage_d / recoveryStage_m (ω U B W s κ X i) in M using I :=
  ⟪∀ q, Finite_d(ω,q) → Incl_d(q,X) → ∀ b ∈ X, ∀ c ∈ X, CutTest_d(U,B,W,s,κ,q,b,c,i)⟫

theoremₛ RecoveryStage_d.mono (h : RecoveryStage_d (pairs Z) ω U B W s κ X i)
    (src : Basis Z ω U B W s) (ij : M.MemberSubset i j) :
    RecoveryStage_d (pairs Z) ω U B W s κ X j :=
  fun _ a b _ c _ d => (h _ a b _ c _ d).mono src ij

theoremₛ recover_stage (base : Base Z ω κ) (src : Basis Z ω U B W s)
    (ku : M.MemberSubset κ U) (small : Few_d (pairs Z) κ X) :
    ∃ i, M.mem i κ ∧ RecoveryStage_d (pairs Z) ω U B W s κ X i := by
  let I := pairs Z
  obtainₛ T, un := ⟪X ∪ κ⟫
  have each (q b : M.Domain) : ∃ i, M.mem i κ ∧ ∀ c, M.mem c X →
      CutTest_d U B W s κ q b c i := by
    obtainₛ R, _rel, read := ⟪c, i ∈ T | CutTest_d(U,B,W,s,κ,q,b,c,i)⟫ using I
    exact base.stage_of_table un read small (fun _ _ => cut_test base src ku _ _ _)
      (fun _ _ _ _ _ jk ij h => h.mono src ((base.ord.mem jk).transitive _ ij))
  have all (q : M.Domain) : ∃ i, M.mem i κ ∧ ∀ b, M.mem b X → ∀ c, M.mem c X →
      CutTest_d U B W s κ q b c i := by
    obtainₛ R, _rel, read := ⟪b, i ∈ T | ∀ c ∈ X, CutTest_d(U,B,W,s,κ,q,b,c,i)⟫ using I
    exact base.stage_of_table un read small (fun _ _ => each q _)
      (fun _ _ _ _ _ jk ij h _ m => (h _ m).mono src ((base.ord.mem jk).transitive _ ij))
  obtain ⟨J,seed,sz⟩ := base.finite_seeds small
  obtainₛ P, up := ⟪J ∪ κ⟫
  obtainₛ R, _rel, read := ⟪q, i ∈ P | ∀ b ∈ X, ∀ c ∈ X, CutTest_d(U,B,W,s,κ,q,b,c,i)⟫ using I
  obtain ⟨i,ik,h⟩ := base.stage_of_table up read sz (fun q _ => all q)
    (fun _ _ _ _ _ jk ij r _ m _ n => (r _ m _ n).mono src ((base.ord.mem jk).transitive _ ij))
  exact ⟨i,ik,fun q f v => h q ((seed _).mpr ⟨v,f⟩)⟩

end InfinitaryCombinatorics.Jensen.Morass
