import InfinitaryCombinatorics.PCF.UniformAnchorLaw

/-!
# A coordinatewise upper bound holding uniformly over all anchor choices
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
def BoundsAtSite (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (S : Set (Point δ))
    (i j : Point δ) (n : ℕ) (ν : Cardinal.{u}) : Prop :=
  (∃ W, CutLaw S i W ∧ RowAnchor μ B j W) ∧
  ∀ W, CutLaw S i W → RowAnchor μ B j W →
    (W.Eventually fun t => (t,n+1) ∈ B ν) ∧
    ∀ γ, HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length γ) → γ ≤ ν

theorem StablePanelLaw.uniform_value (h : StablePanelLaw k μ B Y₀ i τ U)
    (hs : FloorPanelStack k μ B R d Y₀) (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E)
    (hk : ∀ t, ℵ₀ ≤ k t) (hp : ∀ t, #(Point δ) < k t)
    (hw : ∀ t, pseudopower (omegaStep (k t)) = Order.succ (omegaStep (k t)))
    (hB : JechSystem (rowArray k) B)
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν))
    (hl : ν < μ) :
    ∃ a, ∀ l ≥ a, U.Eventually fun j => BoundsAtSite k μ B (Y₀ l) i j n ν := by
  have hu := (h.cut 0).ultra
  have he : U.Eventually (PureQuery μ B (n,ν)) :=
    (pure_query_iff hu).mpr ⟨hl,pairedRow_generator hk hp hB hu hv⟩
  obtain ⟨a,ha⟩ := h.uniform_anchor hs hdm hRE hk hp hw hB he
  refine ⟨a,?_⟩
  intro l hle
  obtain ⟨V,b,hp'⟩ := h.panels l
  apply U.eventually_mono (U.eventually_and (ha _ hle) hp'.anchored)
  rintro j ⟨hj,_,_,_,_,_,hx⟩
  refine ⟨⟨V j,hp'.law j,hx⟩,?_⟩
  intro W hW hq
  have hit := ((pure_query_iff hW.ultra).mp (hj W hW hq)).2
  exact ⟨hit,fun _ ht => pairedRow_le_of_generator hk hp hB hW.ultra ht hit⟩

end InfinitaryCombinatorics.PCF
