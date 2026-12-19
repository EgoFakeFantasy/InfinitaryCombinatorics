import InfinitaryCombinatorics.PCF.Sh805.CountablePanelLift
import InfinitaryCombinatorics.PCF.Sh805.TerminalSquareSurvival

/-!
# A single countable screen preserving all low readings and detecting all high ones
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

theorem SquareReadings.exact_at (hr : SquareReadings μ β c)
    (hl : β n ≤ omegaSquareStep μ) : c n = β n :=
  (hr n).2.resolve_right fun he => he.not_ge ((hr n).1.trans hl)

theorem SquareReadings.high_at (hr : SquareReadings μ β c)
    (hl : omegaSquareStep μ < β n) : omegaSquareStep μ < c n :=
  (hr n).2.elim (fun he => hl.trans_eq he.symm) id

end InfinitaryCombinatorics.PCF

/-!
# Realize every low missing reading exactly, or witness a strict square jump
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

theorem SquareTall.certificate (hs : SquareTall k X i) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀) :
    ∃ ν, omegaSquareStep (k i) < ν ∧ TerminalSquareCertificate k X i ν := by
  obtain ⟨τ,hτ,U,hU,ht⟩ := hs
  have hle : omegaStep (k i) ≤ omegaSquareStep (k i) :=
    le_ciSup (f := fun n : ℕ => omegaStep^[n] (k i)) Cardinal.bddAbove_of_small 1
  have hg := hU.gap_of_above h ht
    ((Order.succ_le_of_lt (lt_omegaStep _)).trans_lt (hle.trans_lt hτ))
  obtain ⟨ν,_,he,hcert⟩ := hU.square_terminal h hi ht hg
  exact ⟨ν,he.elim (fun e => hτ.trans_eq e.symm) id,hcert⟩

theorem CutLaw.exact_defect (hU : CutLaw X i U) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀) (ht : TerminalDefect k μ U τ)
    (hle : τ ≤ omegaSquareStep (k i)) : TerminalSquareCertificate k X i τ := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ X) hU.strict_limit)
  have hs := h.continuous.singular h.strict hl h.uncountable (h.large i)
  have hg (j) (hj : j < i) := hU.terminal_gap h.uncountable h.large h.strict hs ht hj
  obtain ⟨ν,hν,he,hcert⟩ := hU.square_terminal h hi ht.value hg
  exact (he.resolve_right fun hx => hx.not_ge (hν.trans hle)) ▸ hcert

end InfinitaryCombinatorics.PCF

/-!
# All sufficiently late positive rows on a single higher ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

structure SquareAboveLadder (k : Point δ → Cardinal.{u}) (C : Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) (a : ℕ) (e : ℕ → Point δ)
    (c : ℕ → Cardinal.{u}) : Prop extends
    StationRowLadder k C i (fun _ _ => True) (aboveSlot a) e c where
  higher : τ < c 0
  cap : c 0 ≤ omegaSquareStep (k i)
  late : ∀ n, τ < c (n+1) ∧ c (n+1) ≤ c 0
  width : ∀ n, Represented (k i) (k i).ord.cof (c n) ∧ c n ≤ pseudopower (k i)

/-- The actual companion values, and not just their upper bounds,
can be kept when the terminal cap is low. -/
theorem CutLaw.square_above_ladder (hU : CutLaw C i U) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀)
    (hgap : ∀ j < i, omegaStep (k j) < k i)
    (hl : ¬ SquareTall k C i) (ha : AllRowsAbove k τ U) :
    ∃ a e c, SquareAboveLadder k C i τ a e c ∧
      ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (aboveSlot a n l) l) U)
        (length (c n)) := by
  obtain ⟨σ,hσ,ht,a,hb⟩ := ha
  have hle : σ ≤ omegaSquareStep (k i) := le_of_not_gt fun hx => hl ⟨σ,hx,U,hU,ht⟩
  choose q hq hq' hv using fun n => hb (a+n) (Nat.le_add_right a n)
  let β : ℕ → Cardinal.{u}
    | 0 => σ
    | n+1 => q n
  have hc (n) : β n ≤ omegaSquareStep (k i) := by
    cases n with
    | zero => exact hle
    | succ n => exact (hq' n).trans hle
  have ht' (n) : HasTrueCofinality (frame (fun l => horizontalRow k (aboveSlot a n l) l) U)
      (length (β n)) := by
    cases n with
    | zero => exact ht
    | succ n => exact hv n
  obtain ⟨e,c,p,hr,hrep⟩ := hU.square_representations
    (M := fun _ _ => True) h hi (fun _ => U.eventually_of_forall (fun _ => trivial)) ht' hgap
  have he : c = β := funext fun n => hr.exact_at (hc n)
  subst c
  exact ⟨a,e,β,⟨p,hσ,hle,fun n => ⟨hq n,hq' n⟩,hrep⟩,ht'⟩

end InfinitaryCombinatorics.PCF

/-!
# A pair of ordinary-width witnesses at a single low defective cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

def SquareCompanion (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) (C : Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) : Prop :=
  τ < μ ∧ τ ∉ range (horizontalRow k 0) ∧
    TerminalSquareCertificate k C i τ ∧
    ∃ a e c, SquareAboveLadder k C i τ a e c

theorem TerraceReflection.square_companion {D : Set (Point δ)}
    (hr : TerraceReflection k μ G C D) (h : CutRowData k μ G C)
    (hD : D ⊆ C) (hi : Order.cof (Iio i) = ℵ₀) (hd : i ∈ D)
    (hl : ¬ SquareTall k C i) (hU : CutLaw D i U) (ht : TerminalDefect k μ U τ) :
    SquareCompanion k μ C i τ := by
  have hV := hU.enlarge hD
  have hle : τ ≤ omegaSquareStep (k i) :=
    le_of_not_gt fun hx => hl ⟨τ,hx,U,hV,ht.value⟩
  refine ⟨ht.below,ht.missing,hV.exact_defect h hi ht hle,?_⟩
  have hm := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hV.strict_limit)
  have hs := h.continuous.singular h.strict hm h.uncountable (h.large i)
  have hg (j) (hj : j < i) := hV.terminal_gap h.uncountable h.large h.strict hs ht hj
  by_contra hn
  apply hU.ultra.1.not_eventually_of_forall_not _
    (hr.above h.uncountable h.large h.continuous h.strict h.vertical h.system hd hU ht hle)
  rintro j ⟨W,hW,_,hw⟩
  obtain ⟨a,e,c,p,_⟩ := hW.square_above_ladder h hi hg hl hw
  exact hn ⟨a,e,c,p⟩

end InfinitaryCombinatorics.PCF

/-!
# Applying the same-cut alternative within an arbitrary original club
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

theorem FiniteRowClub.square_local_failure (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hC : IsClub C)
    (hpure : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (hlo : ¬ PcfProject.Stationary {i | SquareTall k C i}) :
    PcfProject.Stationary {i | Order.cof (Iio i) = ℵ₀ ∧ ¬ SquareTall k C i ∧
      ∃ τ, SquareCompanion k μ C i τ} := by
  obtain ⟨D,hDC,hD,B,hB,hr⟩ := hf.terrace_reflection hm hd hu hk hb hg hc hw hC
  have h : CutRowData k μ B C := ⟨hm,hu,hk,hb,hg,hc,hw,hpure,hB⟩
  obtain ⟨E,hED,_,_,hs⟩ := hf.countable_square_alternative hm hd hu hk hb hg hc he hw hbad hD
  rcases hs with hs|hs
  · refine False.elim (hlo (stationary_mono ?_ hs))
    exact fun _ h' => SquareTall.monotone h'.1 (hED.trans hDC)
  obtain ⟨A,hA,ha⟩ := (not_stationary_iff_exists_club_avoids _).mp hlo
  apply PcfProject.stationary_mono _ (stationary_inter_isClub
    (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu) hs hA)
  rintro i ⟨⟨hi,_,U,hU,τ,ht⟩,hia⟩
  have hV := hU.enlarge hED
  have hiD := strictLimitPoints_subset_of_dirSupClosed hD.dirSupClosed hV.strict_limit
  exact ⟨hi,ha i hia,τ,hr.square_companion h hDC hi hiD (ha i hia) hV ht⟩

end InfinitaryCombinatorics.PCF

/-!
# Ordinary pseudopower certificates for the two countable-cofinality branches
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

/-- If the desired transfer fails, every initial club admits
one good positive-row club witnessing one of these alternatives.
The high certificate need not be an illegal terminal value. On
the low side the two ladders use the same cut, not the same law. -/
theorem FiniteRowClub.countable_terminal_certificates (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hA : IsClub A) :
    ∃ C ⊆ A, IsClub C ∧
      (∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
        ρ ∈ range (fun j => finStep (k j) (n+1))) ∧
      (PcfProject.Stationary {i | Order.cof (Iio i) = ℵ₀ ∧
        ∃ ν, omegaSquareStep (k i) < ν ∧ TerminalSquareCertificate k C i ν} ∨
       PcfProject.Stationary {i | Order.cof (Iio i) = ℵ₀ ∧ ¬ SquareTall k C i ∧
        ∃ τ, SquareCompanion k μ C i τ}) := by
  obtain ⟨C,hsub,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw hA
  refine ⟨C,hsub,H.ambient,H.rows,?_⟩
  by_cases hs : PcfProject.Stationary {i | SquareTall k C i}
  · have h := H.cutRowData hm hu hk hb hg hc hw
    apply Or.inl
    apply PcfProject.stationary_mono _ (stationary_countable_square hd hu hk hg hc H.ambient hs)
    rintro i ⟨hi,hcf⟩
    exact ⟨hcf,hi.certificate h hcf⟩
  exact Or.inr (hf.square_local_failure hm hd hu hk hb hg hc he hw hbad H.ambient H.rows hs)

end InfinitaryCombinatorics.PCF
