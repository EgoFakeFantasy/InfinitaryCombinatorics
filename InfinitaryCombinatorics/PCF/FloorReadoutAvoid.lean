import InfinitaryCombinatorics.PCF.FloorReadoutLeak

/-!
# No alternative address witnesses on bounded floors for maximal tests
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

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
def AllSlabsLow (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) : Prop :=
  ∀ d, ∃ A, FloorCover k B (terminalFloor k B R d) i τ A ∧
    (∀ x ∈ addressSlab k B R i d, ∃ t ∈ A, x ∈ B (horizontalRow k 0 t)) ∧
    ∀ ν, OnSupport (rowArray k) (addressSlab k B R i d) ν →
      ∃ t ∈ A, ν ≤ horizontalRow k 0 t ∧ horizontalRow k 0 t < τ

theorem DominantTrace.low_slabs (h : DominantTrace k μ B E R)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hr : R ⊆ E) (hU : CutLaw R i U)
    (ht : TerminalDefect k μ U τ) (hn : ¬ OnOneFloor k B R i τ) :
    AllSlabsLow k B R i τ := by
  obtain ⟨F,hF⟩ := h.floors hk hp hB hU.strict_limit.1 hr (h _ _ _ hU ht).2.1 ht.below hn
  exact fun d => ⟨F d,hF d,(hF d).controls_slab hk hp hB,fun _ => (hF d).bounds_slab hk hp hB⟩

theorem AllSlabsLow.avoid (h : AllSlabsLow k B R i τ)
    (hu : H.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (rowArray k) H) (length τ)) (d : ℕ) :
    H.Eventually fun x => x ∉ addressSlab k B R i d := by
  apply (hu.eventually_or_eventually_not (addressSlab k B R i d)).resolve_left
  intro hm
  obtain ⟨_,_,_,ha⟩ := h d
  obtain ⟨_,_,hle,hlt⟩ := ha τ ⟨H,hu,fun hx =>
    (hu.small_iff_not_eventually _).mp hx hm,ht⟩
  exact hlt.not_ge hle

end InfinitaryCombinatorics.PCF
