import InfinitaryCombinatorics.PCF.PersistentLowTest

/-!
# A common all-filter block unless every rectangle has a lower hit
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
theorem ExactPanel.stable_or_low (h : ExactPanel k μ B R i U τ V b) (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (Z : Set ℕ) :
    (∃ Y ⊆ Z, IsCofinal Y ∧ U.Eventually fun j => StableInner k τ Y (V j) (s j)) ∨
      PersistentLows s U τ Z := by
  classical
  by_cases hn : PersistentLows s U τ Z
  · exact Or.inr hn
  unfold PersistentLows at hn
  push Not at hn
  obtain ⟨Y,hy,hY,A,hA,hν⟩ := hn
  refine Or.inl ⟨Y,hy,hY,?_⟩
  have hV (j) := (h.law j).ultra
  apply U.eventually_mono (U.eventually_and hA (h.all_bounds hs hk hp hB))
  rintro j ⟨hj,hj'⟩
  have hrig (γ) (hg : HeightHit (s j) Y γ) : γ = τ :=
    le_antisymm ((hj' Y γ hg).trans (h.cap j))
      (le_of_not_gt fun hlt => hν γ hlt ⟨j,hj,hg⟩)
  have ht := heightTrace_of_unique (hs.regular hk hV j)
    (hs.countable_lt hk (hV j)) hY hrig
  have hval (L : Ideal (ULift.{u} ℕ)) (hL : L.IsUltrafilterDual) (hle : (heightFr Y).Le L) :
      HasTrueCofinality (frame (s j) L) (length τ) := by
    obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (hs.regular hk hV j) hL
    exact hrig ν ⟨L,hL,hle,hv⟩ ▸ hv
  obtain ⟨W,hW,hl⟩ := exists_ultrafilterDual_ideal_extending _ (heightFr_proper.{u} hY)
  have hτ : b j = τ := le_antisymm (h.cap j) (hj' Y τ ⟨W,hW,hl,hval W hW hl⟩)
  have hb : HasTrueCofinality (frame (horizontalRow k 0) (V j)) (length τ) := hτ ▸ h.value j
  refine ⟨hb,ht,?_⟩
  intro L hL hle
  have hL' := freeHeights_of_extends hL hle
  exact ⟨hb,hval L hL hle,hL'.sites hk hp hw hB (hV j) hb,
    hs.heights hk hp (hV j) hL' (hval L hL hle)⟩

end InfinitaryCombinatorics.PCF
