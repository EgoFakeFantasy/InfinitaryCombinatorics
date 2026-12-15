import InfinitaryCombinatorics.PCF.CommonHeightLimit

/-!
# The same inner value in both orders along narrow pure rows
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


  {S' : Set ℕ} {N : ℕ} {X' : Ideal (Point δ)} {L : Ideal (ULift.{u} ℕ)}
  {J : Point δ → Ideal (ULift.{u} ℕ)} {H : Point δ → Ideal (Point δ × ℕ)}
  {c : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {t : ℕ → Fin N → Cardinal.{u}}
/-- The outside law is fixed, and the inside height law is arbitrary
but common. This is a statement about true products, not just labels. -/
def SameInnerOrder (k : Point δ → Cardinal.{u}) (τ : Cardinal.{u})
    (V : Ideal (Point δ)) (L : Ideal (ULift.{u} ℕ))
    (a : ULift.{u} ℕ → Cardinal.{u}) : Prop :=
  HasTrueCofinality (frame (horizontalRow k 0) V) (length τ) ∧
  HasTrueCofinality (frame a L) (length τ) ∧
  HasTrueCofinality (frame (rowArray k) (sitesOutside V L)) (length τ) ∧
  HasTrueCofinality (frame (rowArray k) (heightsOutside V L)) (length τ)

theorem ExactPanel.common_law (h : ExactPanel k μ B R i U τ V b)
    (hs : PureProfile k V s) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (hτ : TerminalDefect k μ U τ) (hL : FreeHeights L) (hn : NarrowAlong k R i τ L) :
    U.Eventually fun j => SameInnerOrder k τ (V j) L (s j) := by
  obtain ⟨c,hc⟩ := h.exchange hs hk hp hw hB hu hτ (J := fun _ => L) (fun _ => hL)
  obtain ⟨x,hx⟩ := h.narrow_slot hs hu hL hn
  obtain ⟨ρ,hρ,hv⟩ := ultra_tcf_indexed hc.regular hu
  have ht : τ.IsRegular := unique_tcf _ hv hc.profile ▸ hρ
  have hm := hc.common hs hk hp hu (fun j => (h.law j).ultra) hL ht hx
  apply U.eventually_mono (U.eventually_and hm hc.bound)
  rintro j ⟨h1,h2⟩
  have he : b j = τ := le_antisymm (h.cap j) (h1 ▸ h2)
  exact ⟨he ▸ h.value j,h1 ▸ hc.pure j,he ▸ hc.site j,h1 ▸ hc.height j⟩

end InfinitaryCombinatorics.PCF
