import Formalizations.CHBracket.Chosen

/-!
# Every finite colouring name has an ω₁-set using at most two colours

The second lift is used on a finite partition. This step does not
require it to preserve arbitrary suprema. The same sequence witnesses
the bound for both orientations of each pair.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {I A C : Type} [CompleteBooleanAlgebra A]

def BooleanTwo (I A C : Type) [CompleteBooleanAlgebra A] : Prop :=
  ∀ v : ColorName I A C, ∀ b : A, b ≠ ⊥ →
    ∃ d ≤ b, d ≠ ⊥ ∧ ∃ u : SelectionName I A, ∃ a c : C, ∀ α β, α ≠ β → ∀ i j,
      d ⊓ u.cell α i ⊓ u.cell β j ≤ v.cell i j a ⊔ v.cell i j c

theorem both_ways {v : ColorName I A C} {u : SelectionName I A} {d : A} {a c : C}
    (h : ∀ α β, α < β → ∀ i j, d ⊓ u.cell α i ⊓ u.cell β j ≤ v.cell i j a ⊔ v.cell i j c) :
    ∀ α β, α ≠ β → ∀ i j, d ⊓ u.cell α i ⊓ u.cell β j ≤ v.cell i j a ⊔ v.cell i j c := by
  intro α β ne i j
  rcases ne.lt_or_gt with l|l
  · exact h _ _ l _ _
  rw [inf_right_comm,v.sym i j]
  exact h _ _ l _ _

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]
  {Y : Type} [Finite Y]

theorem finite_cover (v : ColorName (Stage κ) (B κ) Y) :
    (⨆ c, M.twice (fun i j => v.cell i j c)) = ⊤ := by
  let := Fintype.ofFinite Y
  let g (c : Y) (i j) := v.cell i j c
  have cover : (⨆ c, g c) = ⊤ := by
    funext i j
    simp only [iSup_apply,g,Pi.top_apply,v.total]
  have top : M.twice (Finset.univ.sup g) = ⊤ := by
    rw [Finset.sup_univ_eq_iSup,cover,TopHomClass.map_top]
  rw [map_finset_sup,Finset.sup_univ_eq_iSup] at top
  exact top

include M in
theorem two [Nonempty Y] : BooleanTwo (Stage κ) (B κ) Y := by
  intro v b nz
  obtain ⟨_,⟨r,rfl⟩,rb⟩ := cone_dense.2 _ nz
  obtain ⟨p,l,K,c,h⟩ := M.palette _ (M.finite_cover v) (M.plain r)
  let E (i j) := v.cell i j c.1 ⊔ v.cell i j c.2
  have pal : Palette p K (M.twice E) := by
    change Palette p K (M.twice ((fun i j => v.cell i j c.1) ⊔ (fun i j => v.cell i j c.2)))
    rw [SupHomClass.map_sup]
    exact h
  obtain ⟨a,ap,u,good⟩ := Palette.chosen p K E pal
  have ar : a ≤ r := ap.trans (Family.base_mono (p := M.plain r) l)
  exact ⟨cone a,(cone_mono ar).trans rb,cone_pos _,u,c.1,c.2,both_ways good⟩

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
