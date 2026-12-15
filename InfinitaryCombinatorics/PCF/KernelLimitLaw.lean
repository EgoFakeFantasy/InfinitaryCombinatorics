import InfinitaryCombinatorics.PCF.UniversalAnchorKernel

/-!
# Returns to every level and uniform tail control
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
/-- The universal quantification over laws yields an actual tail of sites
at a fixed depth, not just a set large for a prescribed input. -/
theorem UniversalAnchorKernel.tail (h : UniversalAnchorKernel μ B Y₀ i V)
    (hi : ∃ t, t < i) (l : ℕ) :
    ∃ t < i, ∀ j ∈ Y₀ (l+1) ∩ Iio i, t < j → ReflectingSiteLaw μ B (Y₀ l) i j (V j) := by
  classical
  let X := {j ∈ Y₀ (l+1) ∩ Iio i | ¬ ReflectingSiteLaw μ B (Y₀ l) i j (V j)}
  by_contra hn
  have hp : (cutWindow X i hi).IsProper := by
    rintro ⟨t,ht,hs⟩
    exact hn ⟨t,ht,fun j hj h' => by
      by_contra he
      exact hs j ⟨hj,he⟩ h' trivial⟩
  obtain ⟨W,hw,hle⟩ := exists_ultrafilterDual_ideal_extending _ hp
  obtain ⟨hc,hX⟩ := cutWindow.law hw hle (C := Y₀ (l+1)) (fun _ hx => hx.1)
  exact hw.1.not_eventually_false (W.eventually_mono (W.eventually_and hX
    (h.anchored l W hc)) fun _ hj => hj.1.2 hj.2)

theorem UniversalAnchorKernel.join (h : UniversalAnchorKernel μ B Y₀ i V)
    (l : ℕ) (hu : CutLaw (Y₀ (l+1)) i U) : CutLaw (Y₀ l) i (U.fubini V) := by
  refine ⟨hu.ultra.fubini V (fun j => (h.base j).ultra),?_,?_⟩
  · exact (Ideal.fubini_eventually_iff U V _).mpr
      (U.eventually_mono (h.anchored l U hu) fun _ hj => hj.cut.sites)
  intro t ht
  exact (Ideal.fubini_eventually_iff U V _).mpr
    (U.eventually_of_forall fun j => (h.base j).finalSeg _ ht)

theorem UniversalAnchorKernel.reflect (h : UniversalAnchorKernel μ B Y₀ i V)
    (hu : CutLaw (Y₀ 1) i U) (hγ : γ < μ)
    (he : (U.fubini V).Eventually fun t => (t,n) ∈ B γ) :
    U.Eventually fun t => (t,n) ∈ B γ :=
  U.eventually_mono (U.eventually_and (h.anchored 0 U hu)
    ((Ideal.fubini_eventually_iff U V _).mp he)) fun _ hj => hj.1.reflect n γ hγ hj.2

end InfinitaryCombinatorics.PCF
