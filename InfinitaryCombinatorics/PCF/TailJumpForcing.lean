import InfinitaryCombinatorics.PCF.ReflectedTerminalCover

/-!
# Each sufficiently high row escapes on the anchored law

If a row value stayed below the indicated jump, its global
address would be at finite height m ≥ n over the cut. The
self-tail at i, reflection on the law and smoothness would
force the forbidden input address into the terminal generator.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

theorem RowAnchor.jump (h : RowAnchor μ B j U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hm : μ.IsSingular) (hb : omegaStep (k i) < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hs : (k i).IsSingular)
    (hB : JechSystem (rowArray k) B) (hC : TracePlateau k μ B C d)
    (hu : CutLaw C i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν))
    (hn : (j,n+1) ∉ B (horizontalRow k 0 i))
    (hi : ∀ m ≥ n, (i,m+1) ∈ B (horizontalRow k 0 i)) :
    finStep (omegaStep (k i)) (n+1) ≤ ν := by
  by_contra! hlo
  have hν := hlo.trans (finStep_lt hb hm _)
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hu.strict_limit)
  have hf := hu.lower hc hg hlim hs (fun j => finStep_regular (hk j) n)
    (fun _ => lt_finStep_succ _ n) ht
  have hval := hC.rows n ν hν ⟨U,hu.ultra,fun he =>
    (hu.ultra.small_iff_not_eventually _).mp he
      (U.eventually_mono hu.sites fun _ h' => h'.1),ht⟩
  obtain ⟨m,hm',he⟩ := finite_level_of_row hs hf hlo hval
  have hj := h.at_value hk hp hB hu.ultra ht hν
  rw [he] at hj
  exact hn (hB.transitive _ (i,m+1) (hi m hm') hj)

def FullRowsOn (k : Point δ → Cardinal.{u}) (U : Ideal (Point δ))
    (i : Point δ) (a : ℕ) (τ : Cardinal.{u}) : Prop :=
  HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) ∧
    omegaStep (omegaStep (k i)) < τ ∧
    ∀ n ≥ a, ∃ ν ≤ τ, HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν) ∧
      finStep (omegaStep (k i)) (n+1) ≤ ν

theorem FullRowsOn.escapes (h : FullRowsOn k U i d τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hu : CutLaw C i U) :
    FullRowExit k C i d := by
  intro n hn
  obtain ⟨ν,_,ht,hv⟩ := h.2.2 n hn
  obtain ⟨ρ,hr,hρ⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun j => finStep_regular (hk j) n) hu.ultra
  exact ⟨ν,⟨unique_tcf _ hρ ht ▸ hr,U,hu.ultra,hu.sites,hu.finalSeg,ht⟩,hv⟩

end InfinitaryCombinatorics.PCF
