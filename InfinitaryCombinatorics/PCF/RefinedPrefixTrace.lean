import InfinitaryCombinatorics.PCF.PrefixSquareBound

/-!
# A simultaneous refinement of the original dominant branch

Use exactly the same row generators. The auxiliary law is on
the wider trace R whose terminal spectrum has the cap. The
outer law is only asked to concentrate on the thinner trace.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Ideal (Point δ)} {σ : Cardinal.{u}}

theorem ReceiverData.reflect_subclub (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < k i)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hR : IsClub R) (hsub : R ⊆ D) :
    ∃ T ⊆ R, IsClub T ∧ TerraceReflection k μ B R T := by
  have hs (i) (hi : i ∈ R) := hc.singular hg (h.limits _ (hsub hi)) hu (hk i)
  obtain ⟨_,_,hl⟩ := traceTerrace_of_club hd hu hk h.system hw hR hs
    (fun n ρ hρ hon => h.rows n ρ hρ (hon.mono (hsub.trans h.sub)))
  exact hl.reflected_club hd hu hk h.system hR

def SharpDefects (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R T : Set (Point δ)) : Prop :=
  ∀ i U τ, CutLaw T i U → TerminalDefect k μ U τ →
    omegaSquareStep (k i) < τ ∧
      ∀ m : ℕ, U.Eventually fun j => ∃ V, CutLaw R i V ∧
        RowAnchor μ B j V ∧ BlockRowsBelow k i τ m V

theorem DominantTrace.sharp (h : DominantTrace k μ B E R)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hRE : R ⊆ E) (hTR : T ⊆ R)
    (hT : IsClub T) (hr : TerraceReflection k μ B R T) : SharpDefects k μ B R T := by
  intro i U τ hU hτ
  have hi := strictLimitPoints_subset_of_dirSupClosed hT.dirSupClosed hU.strict_limit
  exact hr.prefix_square hu hk hc hg hw hB hi hU hτ hRE
    (h i U τ (hU.enlarge hTR) hτ).2.1

end InfinitaryCombinatorics.PCF
