import InfinitaryCombinatorics.PCF.PanelAdvance

/-!
# A panel of true terminal cofinalities at a dominant defect

The outer law, missing value, and panel are fixed before choosing
the block. Either almost all inner laws realize the very same
defect or a single pushforward realizes it further on. This
does not show that either alternative is impossible.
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

def PanelAt (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u}) : Prop :=
  ∃ V b, ExactPanel k μ B R i U τ V b ∧
    ((U.Eventually fun j => b j = τ) ∨ ∃ g l, NamedProjection k μ i U τ b g l)

theorem DominantTrace.panel_at (h : DominantTrace k μ B E R)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hRE : R ⊆ E) (hTR : T ⊆ R)
    (hT : IsClub T) (hr : TerraceReflection k μ B R T)
    (hU : CutLaw T i U) (ht : TerminalDefect k μ U τ) : PanelAt k μ B R i U τ := by
  have hi := strictLimitPoints_subset_of_dirSupClosed hT.dirSupClosed hU.strict_limit
  obtain ⟨W,c,hp⟩ := hr.panel (fun j => (hu.trans (hk j)).le) hi hTR hU
  have hx := hp.exact_panel hu hk hc hg hw hB hU ht hTR hRE h
  refine ⟨W,c,hx,?_⟩
  rcases hx.selection hU.ultra with hc'|⟨g,hg'⟩
  · exact Or.inl hc'
  exact Or.inr ⟨g,hx.project hu hk hc hg he hU.ultra ht hg'⟩

theorem ReceiverData.exact_panels (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) :
    ∃ T ⊆ R, IsClub T ∧ SharpDefects k μ B R T ∧ ∀ i U τ, CutLaw T i U →
      TerminalDefect k μ U τ → PanelAt k μ B R i U τ := by
  obtain ⟨Y,hy,hY,hr⟩ := h.reflect_subclub hd hu hk hg hc hw hR (hRE.trans hED)
  exact ⟨Y,hy,hY,hdm.sharp hu hk hc hg hw h.system hRE hy hY hr,
    fun _ _ _ hU ht => hdm.panel_at hu hk hc hg he hw h.system hRE hy hY hr hU ht⟩

end InfinitaryCombinatorics.PCF
