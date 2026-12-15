import InfinitaryCombinatorics.PCF.TwoPassTrace

/-!
# The full bounded-ideal tower at a club of cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
/-- The same b is fixed at every level. In particular the recursion is
not limited to pairs of defective cuts, and it is an actual scale on
the bounded ideal of every cofinal subfamily. -/
structure RecurrentPrefixTower (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E Q T : Set (Point δ))
    (V : Point δ → Ideal (Point δ)) (b : Point δ → Cardinal.{u}) : Prop where
  table : RelayTable k μ G E Q V b
  club : IsClub T
  sub : T ⊆ Q
  active : T ⊆ relaySites k μ G E Q
  accumulates : T ⊆ StrictLimitPoints (relaySites k μ G E Q)
  interleaved : ∀ i ∈ T, ∀ j ∈ T, i < j → b i < k j
  over : ∀ i ∈ T, k i < b i
  maximum : ∀ i ∈ T, PrefixTop k E i (b i)
  nested : ∀ i ∈ T, ∀ j ∈ T, j ≤ i → G (b j) ⊆ G (b i)
  missed : PcfProject.Stationary {i ∈ T | b i ∉ range (horizontalRow k 0)}
  sharp : ∀ i ∈ T, b i ∉ range (horizontalRow k 0) → omegaSquareStep (k i) < b i
  recursive : ∀ i ∈ T, ∀ S ⊆ relaySites k μ G E Q, ∀ hi : i ∈ StrictLimitPoints S,
    HasTrueCofinality (frame b (cutWindow (S ∩ Iio i) i hi.1)) (length (b i))

theorem RecurrentPrefixTower.restrict (h : RecurrentPrefixTower k μ G E Q T V b)
    (hs : S ⊆ T) (hi : i ∈ StrictLimitPoints S) :
    HasTrueCofinality (frame b (cutWindow (S ∩ Iio i) i hi.1)) (length (b i)) :=
  h.recursive i (strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed
    (strictLimitPoints_mono hs hi)) S (hs.trans h.active) hi

theorem RecurrentPrefixTower.strict (h : RecurrentPrefixTower k μ G E Q T V b) :
    StrictMonoOn b T :=
  fun i hi j hj hij => (h.interleaved i hi j hj hij).trans (h.over j hj)

end InfinitaryCombinatorics.PCF
