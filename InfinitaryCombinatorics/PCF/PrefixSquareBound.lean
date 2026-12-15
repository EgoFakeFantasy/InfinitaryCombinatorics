import InfinitaryCombinatorics.PCF.LateRowArrays

/-!
# The square bound without uncountable cofinality at a dominant cut

The comparison cap needs only be an upper bound on the wider
prefix; for a missing prefix maximum the cap is automatic.
In addition the high row labels are strictly below the cap.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Ideal (Point δ)} {σ : Cardinal.{u}}

def BlockRowsBelow (k : Point δ → Cardinal.{u}) (i : Point δ)
    (τ : Cardinal.{u}) (m : ℕ) (V : Ideal (Point δ)) : Prop :=
  ∃ σ ≤ τ, HasTrueCofinality (frame (horizontalRow k 0) V) (length σ) ∧
    ∃ a : ℕ, ∀ n ≥ a, ∃ t, omegaStep^[m] (k i) ≤ k t ∧
      finStep (k t) (n+1) < τ ∧ finStep (k t) (n+1) ≤ σ ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) V) (length (finStep (k t) (n+1)))

theorem ScreenedRows.below (h : ScreenedRows k i τ σ m V) (hle : σ ≤ τ) :
    BlockRowsBelow k i τ m V := by
  obtain ⟨a,ha⟩ := h.2
  refine ⟨σ,hle,h.1,a,fun n hn => ?_⟩
  obtain ⟨ν,hν,hv,he⟩ := ha _ hn
  obtain ⟨hl,t,ht,rfl⟩ := he.resolve_left (not_lt.mpr (hν.trans hle))
  exact ⟨t,ht,hl,hν,hv⟩

theorem TerraceReflection.prefix_square (h : TerraceReflection k μ B C D)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hi : i ∈ D) (hU : CutLaw D i U)
    (ht : TerminalDefect k μ U τ) (hsub : C ⊆ E) (htop : PrefixTop k E i τ) :
    omegaSquareStep (k i) < τ ∧
      ∀ m : ℕ, U.Eventually fun j => ∃ V, CutLaw C i V ∧
        RowAnchor μ B j V ∧ BlockRowsBelow k i τ m V := by
  constructor
  · by_contra! hlt
    apply hU.ultra.1.not_eventually_false
    apply U.eventually_mono (h.above hu hk hc hg hw hB hi hU ht hlt)
    rintro j ⟨_,hV,_,ha⟩
    exact ha.not_top (hV.enlarge hsub) htop
  intro m
  apply U.eventually_mono (h.screens hu hk hc hg hw hB hi hU ht m)
  rintro j ⟨W,hW,ha,σ,hσ⟩
  exact ⟨W,hW,ha,hσ.below (htop.2 _ ((hW.enlarge hsub).on_prefix hσ.1))⟩

end InfinitaryCombinatorics.PCF
