import InfinitaryCombinatorics.PCF.LimitPanelLaw

/-!
# Pointwise eventual recovery for all competing anchor systems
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
/-- Occurrence at the chosen law becomes unavoidable at all sufficiently
deep levels. The level can depend on the test, never on the competing law. -/
theorem SaturatedPanelLaw.recovery (h : SaturatedPanelLaw k μ B Y₀ i τ U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hy : Antitone Y₀) {p : ℕ × Cardinal.{u}} (he : U.Eventually (PureQuery μ B p)) :
    ∃ d, ∀ l ≥ d, ∀ W, CutLaw (Y₀ l) i W → TerminalDefect k μ W τ →
      RejectedBy (PureQuery μ B) U ⊆ RejectedBy (PureQuery μ B) W →
      W.Eventually (PureQuery μ B p) := by
  classical
  by_contra hn
  push Not at hn
  let G (l : ℕ) : Set (Ideal (Point δ)) :=
    {W | CutLaw (Y₀ l) i W ∧ TerminalDefect k μ W τ ∧
      RejectedBy (PureQuery μ B) U ⊆ RejectedBy (PureQuery μ B) W ∧
      W.Small (PureQuery μ B p)}
  have hg (d) : ∃ W ∈ G d, W.IsUltrafilterDual := by
    obtain ⟨l,hl,W,hw,ht,hs,hn'⟩ := hn d
    exact ⟨W,⟨hw.enlarge (hy hl),ht,hs,(hw.ultra.small_iff_not_eventually _).mpr hn'⟩,hw.ultra⟩
  have ha : Antitone G := by
    intro l m hl W hw
    exact ⟨hw.1.enlarge (hy hl),hw.2⟩
  obtain ⟨W,hW⟩ := law_cluster_of_directed (G := G) ⟨0⟩ hg
    (fun l m => ⟨max l m,ha (le_max_left _ _),ha (le_max_right _ _)⟩)
  have hw : W ∈ RowLimitLaws k μ Y₀ i τ :=
    ⟨fun l => (hW l).cut (fun _ h' => h'.1),
      (hW 0).defect hk hp hB (fun _ h' => ⟨h'.1.ultra,h'.2.1⟩)⟩
  have hs : RejectedBy (PureQuery μ B) U ⊆ RejectedBy (PureQuery μ B) W :=
    fun _ h' => (hW 0).small _ (fun _ hv => hv.2.2.1 h')
  have hp' : p ∈ RejectedBy (PureQuery μ B) W := (hW 0).small _ (fun _ hv => hv.2.2.2)
  exact ((h.cut 0).ultra.small_iff_not_eventually _).mp (h.extremal W hw hs hp') he

end InfinitaryCombinatorics.PCF
