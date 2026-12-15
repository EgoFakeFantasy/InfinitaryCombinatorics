import InfinitaryCombinatorics.PCF.FiniteFloorLabels

/-!
# A countable atlas above the entire reflected prefix

No ultrafilter is fixed when covering the sites of T below i.
At each station the resulting test can be passed at every
sufficiently high floor, not merely on infinitely many floors.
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
structure FloorAtlas (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R T : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (F : ℕ → Set (Point δ)) : Prop where
  cover : ∀ d, FloorCover k B (terminalFloor k B R d) i τ (F d)
  anchored : ∀ j ∈ T ∩ Iio i, ∃ a : ℕ, ∀ d ≥ a, ∃ s ∈ F d, TerminalTest k B s j

theorem TerraceReflection.atlas (h : TerraceReflection k μ B R T)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hi : i ∈ T)
    (hd : DominantTrace k μ B E R) (hr : R ⊆ E)
    (ht : PrefixTop k E i τ) (hlt : τ < μ) (hlo : ∃ j, j < i)
    (hn : ¬ OnOneFloor k B R i τ) : ∃ F, FloorAtlas k B R T i τ F := by
  obtain ⟨F,hF⟩ := hd.floors hk hp hB hlo hr ht hlt hn
  refine ⟨F,hF,?_⟩
  rintro j ⟨hj,hji⟩
  obtain ⟨Y,hY,a,hp',W,hW,ha⟩ := h _ hi _ hj hji
  refine ⟨a,fun d hle => ?_⟩
  obtain ⟨s,hs,hev⟩ := (hF d).covers W
    (hW.enlarge ((hp'.sub_floor hY).trans (terminalFloor_mono hle)))
  exact ⟨s,hs,ha.terminal hk hw hB hp' hW (((hF d).label _ hs).1.trans hlt) hev⟩

theorem FloorAtlas.nested (h : FloorAtlas k B R T i τ F)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hn : d ≤ n) (hj : j ∈ F d) :
    ∃ t ∈ F n, TerminalTest k B t j :=
  (h.cover _).refine (h.cover _) hk hp hB (terminalFloor_mono hn) hj

end InfinitaryCombinatorics.PCF
