import InfinitaryCombinatorics.StrongGuessing.DiagonalTrial
import InfinitaryCombinatorics.StrongGuessing.RegularSplit
import InfinitaryCombinatorics.StrongGuessing.SingularSplit

/-! # Jensen square with built-in guessing

For every uncountable κ, the local equation 2^κ = κ⁺ and Jensen
square yield a single coherent sequence meeting all Ostaszewski
targets. The argument separates the combinatorial partition from
the only use of cardinal arithmetic in the coding step.
-/

noncomputable section
namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


theorem split_of_square (hk : ℵ₀ < κ) (sq : JensenSquare κ) :
    SplitSquare κ (Height κ) := by
  obtain ⟨B,c,t⟩ := sq
  have r : SquareRows κ B := ⟨c,t⟩
  rcases isRegular_or_isSingular hk.le with reg|sg
  · exact regular_split reg hk r
  exact singular_split hk sg r

theorem ostaszewski_of_square (hk : ℵ₀ < κ) (ch : 2 ^ κ = Order.succ κ)
    (sq : JensenSquare κ) : OstaszewskiSquare κ :=
  (split_of_square hk sq).ostaszewski hk.le ch

theorem ostaszewski_iff_square (hk : ℵ₀ < κ) (ch : 2 ^ κ = Order.succ κ) :
    OstaszewskiSquare κ ↔ JensenSquare κ :=
  ⟨OstaszewskiSquare.square,ostaszewski_of_square hk ch⟩

/-- The very same rows have no thread. -/
theorem SquareRows.no_thread (hk : ℵ₀ ≤ κ) {B : Height κ → Set (Height κ)}
    (h : SquareRows κ B) {D : Set (Height κ)} (d : IsClub D)
    (trace : ∀ z ∈ StrictLimitPoints D, B z = D ∩ Iio z) : False := by
  let _a := Cardinal.noMaxOrder (hk.trans (Order.le_succ _))
  let _b := height_nonempty hk
  have f : SquareSystem κ (fun z => {B z}) := by
    refine fun z l => ⟨singleton_nonempty _,?_⟩
    rintro _ (rfl : _ = B z)
    exact ⟨h.clubs.1 z l,h.short z l,fun y yz a => (h.clubs.2 z l y yz a).symm⟩
  exact f.no_thread hk (height_large hk) d (fun z a => (trace z a).symm)

/-- For every target and length, the full set of witnesses is
stationary and nonreflecting. -/
theorem OstaszewskiRows.nonreflecting (h : OstaszewskiRows κ C)
    (hc : Order.cof X ≠ ℵ₀) (a : Targets κ X)
    {θ : Ordinal.{u}} (lt : θ < κ.ord) (lim : Order.IsSuccLimit θ) :
    InfinitaryCombinatorics.Stationary {z | Limit z ∧ typeLT (C z) = θ ∧ Hits a (C z)} ∧
    Nonreflecting {z | Limit z ∧ typeLT (C z) = θ ∧ Hits a (C z)} :=
  ⟨h.stationary hc a lt lim,h.1.clubs.nonreflecting (fun _ m _ n => m.2.1.trans n.2.1.symm)⟩


end InfinitaryCombinatorics.StrongGuessing
