import MorassTwoClockLinks

/-! # Directedness on the continuous sequence of chosen levels

The terminal level is included. For any two incoming arrows to
a limit of selected levels one can use every sufficiently late
selected level for a compatible common suffix.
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

set_predicate ClockAt_d / morassTwoClockAt_m (κ ξ p j b) in M :=
  ⟪rd_entry0_sat_l(j,b,p) ∨ (Same_d(j,κ) ∧ Same_d(b,ξ))⟫

set_predicate ClockCoverage_d / morassTwoClockCoverage_m (κ F ξ d p) in M :=
  ⟪∀ j b, ClockAt_d(κ,ξ,p,j,b) → Formula.satisfies_isLimitOrdinal_iff(j) →
    Formula.satisfies_isLimitOrdinal_iff(b) ∧
    ∀ i k f g, Leg_d(F,i,b,f) → Leg_d(F,k,b,g) → ∃ l ∈ j, ∀ h ∈ j, l ∈ h →
      ∀ c, rd_entry0_sat_l(h,c,p) → ∃ u w n,
        Leg_d(F,i,c,u) ∧ Leg_d(F,k,c,w) ∧ StemLeg_d(F,κ,ξ,d,c,b,n) ∧
          Product_d(u,n,f) ∧ Product_d(w,n,g)⟫

theoremₛ SlotClock_d.below (clock : SlotClock_d C κ F ξ q p)
    (a₀ : ClockAt_d κ ξ p j b) (e : Rd_entry_d i a p) (ij : M.mem i j) : M.mem a b := by
  rcases a₀ with v|⟨_,rfl⟩
  · exact (clock.1.strict e v).mp ij
  exact (clock.1.fn.bound_l e).2

theoremₛ SlotClock_d.unbounded (clock : SlotClock_d C κ F ξ q p)
    (a₀ : ClockAt_d κ ξ p j b) (lim : M.IsLimitOrdinal j) (rb : M.mem r b) :
    ∃ i, M.mem i j ∧ ∃ a, Rd_entry_d i a p ∧ M.mem r a := by
  rcases a₀ with v|⟨rfl,rfl⟩
  · exact clock.2.2.2.1 _ _ v lim _ rb
  obtain ⟨_,_,e,l⟩ := clock.2.2.1 _ rb
  exact ⟨_,(clock.1.fn.bound_l e).1,_,e,l⟩

theoremₛ SlotClock_d.coverage (clock : SlotClock_d C κ F ξ q p)
    (ox : M.IsOrdinal ξ) (d₀ : Leg_d F κ ξ d) (stems : StemFamily_d F κ ξ d) :
    ClockCoverage_d κ F ξ d p := by
  intro j b p₀ lim
  have info : M.mem κ b ∧ Le_d b ξ := by
    rcases p₀ with e|⟨_,rfl⟩
    · exact ⟨clock.2.1 _ _ e,.inr (clock.1.fn.bound_l e).2⟩
    exact ⟨d₀.1,.inl rfl⟩
  have ob := info.2.ord ox
  have lb : M.IsLimitOrdinal b := by
    refine ⟨ob,⟨_,info.1⟩,?_⟩
    intro r rb
    obtain ⟨_,ij,_,e,l⟩ := clock.unbounded p₀ lim rb
    exact ⟨_,clock.below p₀ e ij,l⟩
  refine ⟨lb,?_⟩
  intro i k f g u w
  obtain ⟨_,rb,bound⟩ := (stems.1 _ info.1 info.2).2.2 lb _ _ _ _ u w
  obtain ⟨_,lj,_,e,lt⟩ := clock.unbounded p₀ lim rb
  refine ⟨_,lj,?_⟩
  intro h hj lh c hc
  have cb := clock.below p₀ hc hj
  exact bound _ cb ((ob.mem cb).transitive _ ((clock.1.strict e hc).mp lh) _ lt)

end InfinitaryCombinatorics.Jensen.MorassTwo
