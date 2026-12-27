import MorassTwoChangeLimit

/-! # An ordinal-indexed system of comparisons

Each stage has an ordinal of marks. Earlier stages have a unique
comparison into it, and compositions agree. At a nonzero limit,
the earlier images together must cover the new ordinal.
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

set_predicate OrdinalPlan_d / morassTwoOrdinalPlan_m (κ Γ B) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(Γ) ∧ (∀ l ∈ Γ, l ∈ κ) ∧
    Table_d(B,Γ) ∧ NarrowLevels_d(B,Γ,κ) ∧
    (∀ j ∈ Γ, ∀ i ∈ j, ∃ t, Map_d(B,i,j,t)) ∧
    (∀ j ∈ Γ, ∀ i t s, Map_d(B,i,j,t) → Map_d(B,i,j,s) → Same_d(t,s)) ∧
    (∀ j ∈ Γ, ∀ i σ β A C t, Cell_d(B,i,σ,A) → Cell_d(B,j,β,C) →
      Map_d(B,i,j,t) → Arrow_d(σ,β,t)) ∧
    (∀ k ∈ Γ, ∀ i j t s r, Map_d(B,i,j,t) → Map_d(B,j,k,s) → Map_d(B,i,k,r) →
      Product_d(t,s,r)) ∧
    ∀ k ∈ Γ, Formula.satisfies_isLimitOrdinal_iff(k) → ∀ δ C, Cell_d(B,k,δ,C) →
      ∀ z ∈ δ, ∃ i t d, Map_d(B,i,k,t) ∧ rd_entry0_sat_l(d,z,t)⟫

namespace OrdinalPlan_d
variable (plan : OrdinalPlan_d κ Γ B)
include plan

theoremₛ rows : Morass.Table_d B Γ := plan.2.2.1

theoremₛ small (jΓ : M.mem j Γ) (c : Cell_d B j β C) : M.mem β κ :=
  plan.2.2.2.1 _ jΓ _ _ c

theoremₛ leg (jΓ : M.mem j Γ) (ij : M.mem i j) : ∃ t, Map_d B i j t :=
  plan.2.2.2.2.1 _ jΓ _ ij

theoremₛ unique (jΓ : M.mem j Γ) (a : Map_d B i j t) (b : Map_d B i j s) : t = s :=
  plan.2.2.2.2.2.1 _ jΓ _ _ _ a b

theoremₛ arrow (jΓ : M.mem j Γ) (ci : Cell_d B i σ A) (cj : Cell_d B j β C)
    (t₀ : Map_d B i j t) : Arrow_d σ β t :=
  plan.2.2.2.2.2.2.1 _ jΓ _ _ _ _ _ _ ci cj t₀

theoremₛ product (kΓ : M.mem k Γ) (a : Map_d B i j t) (b : Map_d B j k s)
    (c : Map_d B i k r) : Product_d t s r :=
  plan.2.2.2.2.2.2.2.1 _ kΓ _ _ _ _ _ a b c

theoremₛ covers (kΓ : M.mem k Γ) (lim : M.IsLimitOrdinal k)
    (ck : Cell_d B k δ C) (zd : M.mem z δ) :
    ∃ i t d, Map_d B i k t ∧ Rd_entry_d d z t :=
  plan.2.2.2.2.2.2.2.2 _ kΓ lim _ _ ck _ zd

end OrdinalPlan_d

end InfinitaryCombinatorics.Jensen.MorassTwo
