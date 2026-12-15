import InfinitaryCombinatorics.PCF.CoincidenceClub

/-!
# One omitted terminal forces all sufficiently late tests

Transitivity transfers a *single* missed site to every terminal
coordinate in the same generator above that site. The starting
level of the jumps is fixed by the omitted site, not chosen anew
at each coordinate. No countable completeness of the law is used.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

  {f : ℕ → ℕ} {l : Point δ} {A R : Set (Point δ)}

/-- Actual missing label at a tail law; the support is supplied separately. -/
structure TerminalDefect (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (U : Ideal (Point δ)) (τ : Cardinal.{u}) : Prop where
  below : τ < μ
  missing : τ ∉ range (horizontalRow k 0)
  value : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)

theorem terminal_generator_large (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    U.Eventually fun j => (j,0) ∈ B τ := by
  have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
  have hp' (j) := (hp j).trans (base_lt_horizontalRow k 0 j)
  have hg := (hB.generates τ).comap (fun j => (j,0)) (rowArray_regular hk) hp'
  exact (hu.small_or_compl_small _).resolve_left (ultra_generator hr hp' hg hu ht)

def OmissionSites (k : Point δ → Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (D : Set (Point δ))
    (l : Point δ) : Set (Point δ) :=
  {j ∈ D | l < j ∧ (l,0) ∉ B (horizontalRow k 0 j)}

theorem ReceiverTests.omission (h : ReceiverTests k B P r f D)
    (hp : Monotone P) (hl : l ∈ P d ∩ D) (hj : i ∈ OmissionSites k B D l) :
    ∀ n ≥ d, TailJumpSystem k (P (f n)) i (r (f n)) :=
  fun n hn => (h i hj.1 n).resolve_left fun ht =>
    hj.2.2 (ht.1 l ⟨hp hn hl.1,hl.2⟩ hj.2.1)

theorem CutLaw.omission (h : CutLaw D i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hl : l < i) (hn : (l,0) ∉ B τ) :
    U.Eventually (OmissionSites k B D l) := by
  have he := terminal_generator_large hk hp hB h.ultra ht
  refine U.eventually_mono (U.eventually_and (U.eventually_and h.sites he)
    (h.finalSeg l hl)) (fun j hj => ⟨hj.1.1.1,hj.2,?_⟩)
  exact fun hlj => hn (hB.transitive _ (j,0) hj.1.2 hlj)


end InfinitaryCombinatorics.PCF
