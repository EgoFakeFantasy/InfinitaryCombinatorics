import InfinitaryCombinatorics.PCF.FixedFloorGraph

/-!
# Exact graph values for all schedules and all recodings of a decoded mark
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
  {N₀ : Point δ → ℕ} {F₀ : Finset Cardinal.{u}} {e : ℕ → ℕ}
structure ScheduledGraphValue (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ)) (i : Point δ)
    (U : Ideal (Point δ)) (V : Point δ → Ideal (Point δ))
    (g : Point δ → ℕ) (ν : Cardinal.{u}) : Prop where
  initial : HasTrueCofinality (frame (pairedRow k g) (U.fubini V)) (length ν)
  stable : ∀ J : Point δ → ℕ → Point δ → Ideal (Point δ),
    (∀ j m, UniversalAnchorKernel μ B Y₀ i (J j m)) → ∀ M : Point δ → ℕ,
      HasTrueCofinality (frame (pairedRow k g) (U.fubini (scheduledReturn V J M))) (length ν)

theorem SiteScheduleWitness.graph_orbit (h : SiteScheduleWitness k μ B Y₀ i τ U V)
    (hY : TracePlateau k μ B (Y₀ 0) d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B)
    {g : Point δ → ℕ} (hd : DecodedHeight μ B Y₀ i U V g) (he : ∀ t, d ≤ e (g t)) :
    ∃ ν ≤ τ, ScheduledGraphValue k μ B Y₀ i U V (e ∘ g) ν := by
  obtain ⟨Z,hz⟩ := h.kernel
  have hu := h.source.ultra
  have ht : TerminalDefect k μ (U.fubini V) τ :=
    h.returned (fun _ _ => Z) (fun _ _ => hz) (fun _ => 0)
  have hc := h.emission.join hu 0
  obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (e ∘ g))
    (fun t => rowArray_regular hk (t,e (g t)+1)) hc.ultra
  have hl := hY.graph_le hk hp hB hc ht he hv
  exact ⟨ν,hl,hv,fun _ hj M => hd.preserve h.emission hk hp hB hu hj M
    (hl.trans_lt ht.below) hv⟩

end InfinitaryCombinatorics.PCF
