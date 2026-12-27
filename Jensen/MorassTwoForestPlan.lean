import MorassTwoOrdinalPlan

/-! # Ordered branches with continuous limit vertices

Each vertex has a linearly ordered set of specified predecessors.
At a successor the last predecessor can be any old vertex. A limit
vertex sees cofinally many predecessors and is covered by their
images. Vertices on different branches need no comparison.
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

set_predicate LastParent_d / morassTwoLastParent_m (B h l t) in M :=
  ⟪Map_d(B,l,h,t) ∧ ∀ r s, Map_d(B,r,h,s) → Le_d(r,l)⟫

set_predicate ForestPlan_d / morassTwoForestPlan_m (κ Γ B) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(Γ) ∧ (∀ h ∈ Γ, h ∈ κ) ∧
    Table_d(B,Γ) ∧ NarrowLevels_d(B,Γ,κ) ∧
    (∀ h ∈ Γ, ∀ i t s, Map_d(B,i,h,t) → Map_d(B,i,h,s) → Same_d(t,s)) ∧
    (∀ h ∈ Γ, ∀ i σ β A C t, Cell_d(B,i,σ,A) → Cell_d(B,h,β,C) →
      Map_d(B,i,h,t) → Arrow_d(σ,β,t)) ∧
    (∀ h ∈ Γ, ∀ i j t s, Map_d(B,i,h,t) → Map_d(B,j,h,s) → i ∈ j →
      ∃ r, Map_d(B,i,j,r) ∧ Product_d(r,s,t)) ∧
    (∀ h ∈ Γ, ∀ p, Formula.satisfies_isSuccessor_iff(h,p) → ∃ l t, LastParent_d(B,h,l,t)) ∧
    ∀ h ∈ Γ, Formula.satisfies_isLimitOrdinal_iff(h) →
      (∀ k ∈ h, ∃ i t, Map_d(B,i,h,t) ∧ k ∈ i) ∧
      ∀ δ C, Cell_d(B,h,δ,C) → ∀ z ∈ δ, ∃ i t d, Map_d(B,i,h,t) ∧ rd_entry0_sat_l(d,z,t)⟫

namespace ForestPlan_d
variable (plan : ForestPlan_d κ Γ B)
include plan

theoremₛ rows : Morass.Table_d B Γ := plan.2.2.1

theoremₛ small (hg : M.mem h Γ) (c : Cell_d B h β C) : M.mem β κ :=
  plan.2.2.2.1 _ hg _ _ c

theoremₛ unique (hg : M.mem h Γ) (a : Map_d B i h t) (b : Map_d B i h s) : t = s :=
  plan.2.2.2.2.1 _ hg _ _ _ a b

theoremₛ arrow (hg : M.mem h Γ) (ci : Cell_d B i σ A) (ch : Cell_d B h β C)
    (m : Map_d B i h t) : Arrow_d σ β t :=
  plan.2.2.2.2.2.1 _ hg _ _ _ _ _ _ ci ch m

theoremₛ factor (hg : M.mem h Γ) (m : Map_d B i h t) (n : Map_d B j h s)
    (ij : M.mem i j) : ∃ r, Map_d B i j r ∧ Product_d r s t :=
  plan.2.2.2.2.2.2.1 _ hg _ _ _ _ m n ij

theoremₛ parent (hg : M.mem h Γ) (hp : M.SuccessorOf h p) : ∃ l t, LastParent_d B h l t :=
  plan.2.2.2.2.2.2.2.1 _ hg _ hp

theoremₛ often (hg : M.mem h Γ) (lim : M.IsLimitOrdinal h) (kh : M.mem k h) :
    ∃ i t, Map_d B i h t ∧ M.mem k i :=
  (plan.2.2.2.2.2.2.2.2 _ hg lim).1 _ kh

theoremₛ covers (hg : M.mem h Γ) (lim : M.IsLimitOrdinal h)
    (c : Cell_d B h δ C) (zd : M.mem z δ) :
    ∃ i t d, Map_d B i h t ∧ Rd_entry_d d z t :=
  (plan.2.2.2.2.2.2.2.2 _ hg lim).2 _ _ c _ zd

end ForestPlan_d

theoremₛ OrdinalPlan_d.forest (plan : OrdinalPlan_d κ Γ B) (Z : M.Models ZF) :
    ForestPlan_d κ Γ B := by
  refine ⟨plan.1,plan.2.1,plan.rows,plan.2.2.2.1,fun _ g _ _ _ => plan.unique g,
    fun _ g _ _ _ _ _ _ => plan.arrow g,?_,?_,?_⟩
  · intro _ hg _ _ _ _ m n ij
    obtain ⟨_,p⟩ := plan.leg (plan.1.transitive _ hg _ n.1) ij
    exact ⟨_,p,plan.product hg p n m⟩
  · intro _ hg _ hp
    obtain ⟨_,m⟩ := plan.leg hg hp.predecessor_mem
    exact ⟨_,_,m,fun _ _ r => (Le_d.pred Z hp).mp r.1⟩
  intro _ hg lim
  refine ⟨?_,fun _ _ c _ => plan.covers hg lim c⟩
  intro k kh
  obtain ⟨_,lh,kl⟩ := lim.2.2 _ kh
  obtain ⟨_,m⟩ := plan.leg hg lh
  exact ⟨_,_,m,kl⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
