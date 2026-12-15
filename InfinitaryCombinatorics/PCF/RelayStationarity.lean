import InfinitaryCombinatorics.PCF.StationaryPrefixTower

/-!
# Stationarity survives the second pass and the final club thinning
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
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
theorem FiniteRowClub.active_defects (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hq : IsClub Q)
    (hG : JechSystem (rowArray k) G) (htest : TestsDefects k μ G R) (hR : Q ⊆ R)
    (hs : Q ⊆ E) (hdm : DominantTrace k μ G E Q) (h : RelayTable k μ G E Q V b) :
    PcfProject.Stationary {i ∈ relaySites k μ G E Q | b i ∉ range (horizontalRow k 0)} := by
  obtain ⟨Z,hZ,_,_,hst⟩ := hf.stationary_terminal_cuts hm hd hu hk hb hg hc he hw hbad hq
  apply stationary_mono _ hst
  rintro i ⟨_,_,X,hX,_,_,τ,hlo,hn,_,_,U,hU,hτ,_⟩
  have hcut := hU.enlarge (hX.trans hZ)
  have ht : TerminalDefect k μ U τ := ⟨hlo,hn,hτ⟩
  have hr := htest.relay hR hdm hcut ht
  have hi : i ∈ relaySites k μ G E Q := ⟨U,τ,hr⟩
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have heq := ((h.active i hi).top h0 hp hG hs).unique (hr.top h0 hp hG hs)
  exact ⟨hi,heq.symm ▸ hn⟩

theorem RelayTable.spaced_club (h : RelayTable k μ G E Q V b)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ j, ξ < k j) :
    ∃ X : Set (Point δ), IsClub X ∧
      ∀ j ∈ X, ∀ i ∈ relaySites k μ G E Q, i < j → b i < k j := by
  have hx (i : Point δ) : ∃ j, i ∈ relaySites k μ G E Q → b i < k j := by
    by_cases hi : i ∈ relaySites k μ G E Q
    · obtain ⟨j,hj⟩ := he _ (h.active i hi).below
      exact ⟨j,fun _ => hj⟩
    exact ⟨i,fun h' => (hi h').elim⟩
  choose g hbound using hx
  obtain ⟨X,hX,hcl⟩ := club_closed_below hd hu g
  exact ⟨X,hX,fun j hj i hi hlt => (hbound i hi).trans (hg (hcl j hj i hlt))⟩

end InfinitaryCombinatorics.PCF
