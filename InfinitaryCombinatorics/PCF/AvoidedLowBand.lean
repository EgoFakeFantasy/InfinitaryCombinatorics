import InfinitaryCombinatorics.PCF.PurifiedHeightBand

/-!
# Avoid finitely many low caps with one anchor, and avoid them along its whole late column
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
def AvoidBand (B : Cardinal.{u} → Set (Point δ × ℕ)) (F : Set Cardinal.{u})
    (x : Point δ) : Prop :=
  ∃ d, ∀ n ≥ d, ∀ ν ∈ F, (x,n+1) ∉ B ν

theorem TerminalDefect.avoid_band (h : TerminalDefect k μ U τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (hf : F.Finite) (hl : ∀ ν ∈ F, ν < τ) :
    U.Eventually (AvoidBand B F) := by
  classical
  have hmiss : U.Eventually fun j => ∀ ν ∈ F, (j,0) ∉ B ν := by
    refine (hu.eventually_or_eventually_not _).resolve_right ?_
    intro hn
    obtain ⟨ν,hν,he⟩ := hu.exists_eventually_of_finset_cover
      (P := fun ν j => (j,0) ∈ B ν) hf.toFinset
      (U.eventually_mono hn (by
        intro j hj
        push Not at hj
        obtain ⟨ν,hν,hv⟩ := hj
        exact ⟨ν,hf.mem_toFinset.mpr hν,hv⟩))
    exact (hl ν (hf.mem_toFinset.mp hν)).not_ge
      (terminal_le_of_mem hk hp hB hu h.value he)
  apply U.eventually_mono hmiss
  intro j hj
  choose! a ha using fun ν hν => missing_pure_tail hk hw hB (hj ν hν)
  obtain ⟨m,hm⟩ := (hf.image a).bddAbove
  exact ⟨m,fun n hn ν hν => ha ν hν n ((hm (mem_image_of_mem a hν)).trans hn)⟩

theorem RowAnchor.low_omitted (h : RowAnchor μ B j U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    {x : Point δ} (hv : HasTrueCofinality
      (frame (pairedRow k (fun _ => n)) U) (length (finStep (k x) (n+1))))
    (hl : ν < μ) (hn : (j,n+1) ∉ B ν) : (x,n+1) ∉ B ν := by
  intro hx
  have hU := hu.pushforward (fun t => (t,n+1))
  have ht := (raw_height_iff hk hp hu (fun _ => n) _).mpr hv
  have he := (hU.small_or_compl_small _).resolve_left
    (ultra_generator (rowArray_regular hk) (rowArray_progressive hk hp)
      (hB.generates _) hU ht)
  exact hn (h n ν hl (U.eventually_mono he
    (fun _ hz => hB.transitive ν _ hx hz)))

end InfinitaryCombinatorics.PCF
