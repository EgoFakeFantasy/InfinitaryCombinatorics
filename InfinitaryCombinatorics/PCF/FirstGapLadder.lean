import InfinitaryCombinatorics.PCF.StrictBlockTransfer
import InfinitaryCombinatorics.PCF.GammaContinuity
import InfinitaryCombinatorics.PCF.MinimalPpTails

/-!
# Reading a whole late ladder across the first actual gap
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}

/-- The first available base beyond the source omega block.
Addresses of later rows are global: they need not belong to S. -/
structure FirstGapLadder (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) (S : Set (Point δ))
    (i t : Point δ) (a : ℕ) (e : ℕ → Point δ) (c : ℕ → Cardinal.{u}) : Prop extends
    StrictBlockLadder k S i a e c where
  later : i < t
  first : IsLeast {j | omegaStep (k i) ≤ k j} t
  address : ∀ n, c (n+1) < μ → ∃ s ≥ t, c (n+1) = finStep (k s) (a+n+1)
  lower : ∀ n, finStep (k t) (a+n+1) ≤ c (n+1)
  large : horizontalRow k 0 t ≤ c 0

theorem StrictBlockLadder.first_gap (p : StrictBlockLadder k T i a e c)
    (h : CutRowData k μ G C) (hs : T ⊆ C) (hy : T ⊆ S)
    (ht : IsLeast {j | omegaStep (k i) ≤ k j} t) :
    FirstGapLadder k μ S i t a e c := by
  have had (n : ℕ) (hn : c (n+1) < μ) : ∃ s ≥ t, c (n+1) = finStep (k s) (a+n+1) := by
    obtain ⟨W,hW,hw⟩ := p.toStationRowLadder.read (n := n+1) (m := a+n+1) (fun _ => rfl)
    obtain ⟨s,he⟩ := h.rows (a+n) _ hn ⟨W,hW.ultra,fun hx =>
      (hW.ultra.small_iff_not_eventually _).mp hx
        (W.eventually_mono hW.sites fun _ hx => hs hx.1),hw⟩
    have he' : finStep (k s) (a+n+1) = c (n+1) := he
    exact ⟨s,ht.2 ((finStep_strictMono_base (a+n+1)).le_iff_le.mp
      ((p.late n).1.trans_eq he'.symm)),he'.symm⟩
  have hlo (n : ℕ) : finStep (k t) (a+n+1) ≤ c (n+1) := by
    rcases lt_or_ge (c (n+1)) μ with hn|hn
    · obtain ⟨s,hst,he⟩ := had n hn
      exact ((finStep_strictMono_base _).monotone (h.strict.monotone hst)).trans_eq he.symm
    exact (finStep_lt (h.below t) h.singular _).le.trans hn
  refine ⟨p.monotone hy,h.strict.lt_iff_lt.mp ((lt_omegaStep _).trans_le ht.1),ht,had,hlo,
    Order.succ_le_of_lt (lt_of_le_of_ne ?_ ?_)⟩
  · by_contra! hx
    obtain ⟨n,hn⟩ := below_omegaStep hx
    exact hn.not_ge ((((finStep_strictMono _).monotone
      (Nat.succ_le_succ (Nat.le_add_left n a))).trans (hlo n)).trans (p.late n).2)
  · intro he
    exact (omegaStep_singular (h.aleph t)).not_isRegular
      (he.symm ▸ (p.toStationRowLadder.regular_over h 0).1)

theorem FirstGapLadder.strict_gap (p : FirstGapLadder k μ S i t a e c) :
    omegaStep (k t) < pseudopower (k i) :=
  (Order.lt_succ _).trans_le (p.large.trans (p.width 0).2)

end InfinitaryCombinatorics.PCF
