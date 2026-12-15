import InfinitaryCombinatorics.PCF.FloorAtlas

/-!
# Choose once on the whole prefix, independently of the law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F : ℕ → Set (Point δ)} {Y : Set (Point δ)}
def AtlasMap (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (T : Set (Point δ)) (i : Point δ) (F : ℕ → Set (Point δ))
    (g : Point δ → Point δ) : Prop :=
  ∀ j ∈ T ∩ Iio i, (g j ∈ ⋃ n, F n) ∧ TerminalTest k B (g j) j

theorem FloorAtlas.select (h : FloorAtlas k B R T i τ F) :
    ∃ a : Point δ → ℕ, ∀ w : Point δ → ℕ, (∀ j ∈ T ∩ Iio i, a j ≤ w j) →
      ∃ g : Point δ → Point δ, AtlasMap k B T i F g ∧
        ∀ j ∈ T ∩ Iio i, g j ∈ F (w j) := by
  classical
  choose! a ha using h.anchored
  refine ⟨a,fun w hw => ?_⟩
  letI : Nonempty (Point δ) := ⟨i⟩
  choose! g hg hv using fun j hj => ha j hj (w j) (hw j hj)
  exact ⟨g,fun j hj => ⟨mem_iUnion.mpr ⟨w j,hg _ hj⟩,hv j hj⟩,hg⟩

theorem FloorAtlas.countable (h : FloorAtlas k B R T i τ F) :
    (⋃ n, F n).Countable :=
  countable_iUnion (fun d => (h.cover d).finite.countable)

theorem FloorAtlas.true_value (h : FloorAtlas k B R T i τ F) (ht : j ∈ ⋃ n, F n) :
    horizontalRow k 0 j < τ ∧ AtTail (horizontalRow k 0) R i (horizontalRow k 0 j) := by
  obtain ⟨d,hd⟩ := mem_iUnion.mp ht
  obtain ⟨hl,ha⟩ := (h.cover d).label _ hd
  exact ⟨hl,ha.mono inter_subset_left⟩

end InfinitaryCombinatorics.PCF
