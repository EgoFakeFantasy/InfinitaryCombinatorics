import MorassHullCollapse

/-! # Testing small injections on two inputs

An arbitrary set r may have entries outside κ × μ or even contain
non-pairs. The test looks only at this rectangle. Passing all tests
would turn the restriction itself into an injection.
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

set_predicate Passes_d / passes_m (μ r a b) in M :=
  ⟪∃ y ∈ μ, rd_entry0_sat_l(a,y,r) ∧
    (∀ z ∈ μ, rd_entry0_sat_l(a,z,r) → Same_d(y,z)) ∧
    (rd_entry0_sat_l(b,y,r) → Same_d(a,b))⟫

theoremₛ failed_pair (Z : M.Models ZF) (no : ¬ M.CardinalLessOrEqual (pairs Z) κ μ)
    (r : M.Domain) : ∃ a, M.mem a κ ∧ ∃ b, M.mem b κ ∧ ¬ Passes_d μ r a b := by
  apply Classical.byContradiction
  intro never
  have test (a b) (ak : M.mem a κ) (bk : M.mem b κ) : Passes_d μ r a b :=
    Classical.byContradiction fun bad => never ⟨a,ak,b,bk,bad⟩
  let I := pairs Z
  obtainₛ P, prod := ⟪κ × μ⟫ using I
  obtainₛ f, cut := ⟪z ∈ r | z ∈ P⟫
  have sub {x y} (e : Rd_entry_d x y f) : Rd_entry_d x y r := by
    obtain ⟨p,k,m⟩ := e
    exact ⟨p,k,((cut _).mp m).1⟩
  have fn : Fn0_d κ μ f := by
    refine ⟨fun p m => (prod _).mp ((cut p).mp m).2,?_,?_⟩
    · intro a ak
      obtain ⟨y,ym,⟨p,k,m⟩,_⟩ := test a a ak ak
      exact ⟨y,ym,p,k,(cut _).mpr ⟨m,(prod _).mpr ⟨a,ak,y,ym,k⟩⟩⟩
    intro a ak x xm y ym e d
    obtain ⟨_,_,_,u,_⟩ := test a a ak ak
    exact (u x xm (sub e)).symm.trans (u y ym (sub d))
  apply no
  refine ⟨f,fn0_function_l (ZF.modelsKP Z) fn,?_⟩
  intro a b y e d
  have ea := fn.bound_l e
  obtain ⟨x,_,_,u,c⟩ := test a b ea.1 (fn.bound_l d).1
  obtain rfl := u y ea.2 (sub e)
  exact c (sub d)

set_predicate Failures_d / failures_m (κ μ T G) in M :=
  ⟪∀ r ∈ T, (∃ p, rd_entry0_sat_l(p,r,G)) ∧
    ∀ p, rd_entry0_sat_l(p,r,G) →
      ∃ a ∈ κ, ∃ b ∈ κ, kpair_sat_l(p,a,b) ∧ ¬ Passes_d(μ,r,a,b)⟫

theoremₛ failures (Z : M.Models ZF) (no : ¬ M.CardinalLessOrEqual (pairs Z) κ μ)
    (T : M.Domain) : ∃ G, Failures_d κ μ T G := by
  let I := pairs Z
  obtainₛ P, prod := ⟪κ × κ⟫ using I
  obtainₛ Q, pairs' := ⟪P × T⟫ using I
  obtainₛ G, cut := ⟪z ∈ Q | ∃ p r, kpair_sat_l(z,p,r) ∧
    ∃ a ∈ κ, ∃ b ∈ κ, kpair_sat_l(p,a,b) ∧ ¬ Passes_d(μ,r,a,b)⟫
  refine ⟨G,?_⟩
  intro r rt
  constructor
  · obtain ⟨a,ak,b,bk,n⟩ := failed_pair Z no r
    obtain ⟨p,h⟩ := I.total a b
    obtain ⟨z,k⟩ := I.total p r
    have m := (prod p).mpr ⟨a,ak,b,bk,h⟩
    exact ⟨p,z,k,(cut _).mpr ⟨(pairs' z).mpr ⟨p,m,r,rt,k⟩,p,r,k,a,ak,b,bk,h,n⟩⟩
  rintro p ⟨z,k,m⟩
  obtain ⟨_,_,_,l,g⟩ := (cut _).mp m
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M k l
  exact g

end InfinitaryCombinatorics.Jensen.Morass
