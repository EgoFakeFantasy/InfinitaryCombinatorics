import InfinitaryCombinatorics.PCF.DelayedReadingTransfer

/-!
# A hereditary reversal on one table, closed at all the prescribed cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
structure ReversalSystem (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (E T D : Set (Point δ)) (a : ℕ) (W : Point δ → Ideal (Point δ))
    (s : ℕ → Point δ → Point δ) : Prop where
  source : PcfProject.Stationary E
  middle : PcfProject.Stationary T
  inner : LateCutKernel k E T a W
  table : ActualAddressTable k μ T W s
  club : IsClub D
  closedAt : ∀ i ∈ D, ClosedAddresses s i
  robust : ∀ S ⊆ T, PcfProject.Stationary S →
    PcfProject.Stationary ((lateFront k S \ lateFront k E) ∩ D)
  reverse : ∀ i ∈ D, i ∉ lateFront k E → ∀ b U, U ∈ HighContact k T b i →
    ∀ m : ℕ, ∃ n ≥ m, ∃ r ν, DelayedReading k W s i U n r ν

theorem ReversalSystem.witness (v : ReversalSystem k μ E T D a W s)
    (hS : S ⊆ T) (hs : PcfProject.Stationary S) :
    PcfProject.Stationary {i ∈ D | ∃ U b, U ∈ HighContact k S b i ∧
        ∀ m : ℕ, ∃ n ≥ m, ∃ r ν, DelayedReading k W s i U n r ν} := by
  apply stationary_mono _ (v.robust S hS hs)
  intro i hi
  obtain ⟨U,b,hb⟩ := lateFront.mem_iff.mp hi.1.1
  exact ⟨hi.2,U,b,hb,v.reverse i hi.2 hi.1.2 b U ⟨hb.1.enlarge hS,hb.2⟩⟩

end InfinitaryCombinatorics.PCF
