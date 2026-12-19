import InfinitaryCombinatorics.PCF.Sh805.Receivers
import InfinitaryCombinatorics.PCF.Sh805.StationLadders

/-!
# Ladders above the first block of positive successors

The exceedance is uniform in every sufficiently late positive row.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section SquareReadings

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

theorem StationRowLadder.regular_over (p : StationRowLadder k X i M v e c)
    (h : CutRowData k μ G C) (n : ℕ) : (c n).IsRegular ∧ k i < c n := by
  let J := (Ideal.finiteSet ℕ).pushforward e
  obtain ⟨U,hU,hu⟩ := exists_ultrafilterDual_ideal_extending _
    (show J.IsProper from Ideal.finiteSet_isProper.pushforward _)
  have hcut : CutLaw X i U := ⟨hU,hu _ ((Ideal.finiteSet ℕ).eventually_of_forall p.sites),
    fun t ht => hu _ (p.finalSeg _ ht)⟩
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ X) hcut.strict_limit)
  have hs := h.continuous.singular h.strict hl h.uncountable (h.large i)
  let a (j) := horizontalRow k (v n j) j
  have hr (j) : (a j).IsRegular := rowArray_regular h.aleph (j,v n j)
  obtain ⟨ν,hν,ht⟩ := ultra_tcf_indexed hr hU
  exact ⟨unique_tcf a ht (p.stable U hU hu n) ▸ hν,
    hcut.lower h.continuous h.strict hl hs hr
      (fun j => base_lt_horizontalRow k (v n j) j) (p.stable U hU hu n)⟩

/-- Slotwise alternatives. Even the high slots are read on one
and the same Fréchet ladder, not on unrelated products. -/
def SquareReadings (L : Cardinal.{u}) (β c : ℕ → Cardinal.{u}) : Prop :=
  ∀ n, c n ≤ β n ∧ (c n = β n ∨ omegaSquareStep L < c n)

end SquareReadings

section SquareLawLadder

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

theorem CutLaw.square_rows (hU : CutLaw X i U) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀) (hM : ∀ n, U.Eventually (M n))
    (ht : ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U)
      (length (β n))) :
    ∃ e c, StationRowLadder k X i M v e c ∧ SquareReadings (k i) β c := by
  let B (n : ℕ) := {ν ∈ range (squareCode (k i)) | ν < β n}
  have hc (n : ℕ) : (B n).Countable :=
    (countable_range (squareCode (k i))).mono (fun _ hz => hz.1)
  obtain ⟨e,c,p,hle,hout⟩ := hU.station_cap h hi hM ht hc (fun _ _ h' => h'.2)
  refine ⟨e,c,p,fun n => ⟨hle n,?_⟩⟩
  rcases (hle n).eq_or_lt with he|he
  · exact Or.inl he
  obtain ⟨hr,hgt⟩ := p.regular_over h n
  exact Or.inr (lt_of_not_ge fun hl =>
    hout n ⟨(squareCode_of_regular (h.aleph i) hr hgt hl).imp (fun _ hx => hx.symm),he⟩)

theorem CutLaw.square_representations (hU : CutLaw X i U) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀) (hM : ∀ n, U.Eventually (M n))
    (ht : ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U)
      (length (β n))) (hgap : ∀ j < i, omegaStep (k j) < k i) :
    ∃ e c, StationRowLadder k X i M v e c ∧ SquareReadings (k i) β c ∧
      ∀ n, Represented (k i) (k i).ord.cof (c n) ∧ c n ≤ pseudopower (k i) := by
  obtain ⟨e,c,p,hr⟩ := hU.square_rows h hi hM ht
  exact ⟨e,c,p,hr,p.represented h hi hgap⟩

end SquareLawLadder

section SquareAboveLadder

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

/-- Slot zero is the terminal value. Slot n+1 is the actual input
row of successor height a+n+1. -/
def aboveSlot (a n : ℕ) (_ : Point δ) : ℕ :=
  match n with
  | 0 => 0
  | m+1 => a+m+1

end SquareAboveLadder

section StrictBlockLadder

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}
  {D : Set (Iio i)} {a d : ℕ} {S : Set (Point δ)}

/-- Slot zero is terminal, slot n+1 is the positive row of
successor height a+n+1. Every slot uses the same Fréchet law. -/
structure StrictBlockLadder (k : Point δ → Cardinal.{u}) (T : Set (Point δ))
    (i : Point δ) (a : ℕ) (e : ℕ → Point δ) (c : ℕ → Cardinal.{u}) : Prop extends
    StationRowLadder k T i (fun _ _ => True) (aboveSlot a) e c where
  higher : omegaStep (omegaStep (k i)) < c 0
  late : ∀ n, finStep (omegaStep (k i)) (a+n+1) ≤ c (n+1) ∧ c (n+1) ≤ c 0
  width : ∀ n, Represented (k i) (k i).ord.cof (c n) ∧ c n ≤ pseudopower (k i)

theorem StrictBlockLadder.monotone (p : StrictBlockLadder k T i a e c) (h : T ⊆ S) :
    StrictBlockLadder k S i a e c :=
  ⟨⟨p.increasing,fun n => ⟨h (p.sites n).1,(p.sites n).2⟩,p.finalSeg,p.tests,
    p.actual,p.stable⟩,p.higher,p.late,p.width⟩

end StrictBlockLadder

section StrictBlockRise

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}
  {D : Set (Iio i)} {a d : ℕ} {S : Set (Point δ)}

/-- The upper comparison is **recomputed** on the ladder. In
particular this does not use any putative monotonicity of the map
from the original high readings to their ladder readings. -/
theorem FullRowsOn.strict_ladder (p : FullRowsOn k U i a τ)
    (h : CutRowData k μ G C) (q : TracePlateau k μ G T d)
    (ha : d ≤ a) (hU : CutLaw T i U) (hi : Order.cof (Iio i) = ℵ₀) :
    ∃ e c, StrictBlockLadder k T i a e c := by
  choose r hr hv hl using fun n => p.2.2 (a+n) (Nat.le_add_right a n)
  let β : ℕ → Cardinal.{u}
    | 0 => τ
    | n+1 => r n
  have ht (n) : HasTrueCofinality (frame (fun l => horizontalRow k (aboveSlot a n l) l) U)
      (length (β n)) := by
    cases n with
    | zero => exact p.1
    | succ n => exact hv n
  have hg := hU.gap_of_above h p.1
    ((Order.succ_le_of_lt (lt_omegaStep _)).trans_lt ((lt_omegaStep _).trans p.2.1))
  obtain ⟨e,c,w,hc,hrep⟩ := hU.square_representations
    (M := fun _ _ => True) h hi (fun _ => U.eventually_of_forall (fun _ => trivial)) ht hg
  have he : omegaStep (omegaStep (k i)) ≤ omegaSquareStep (k i) :=
    le_ciSup (f := fun n : ℕ => omegaStep^[n] (k i)) Cardinal.bddAbove_of_small 2
  obtain ⟨Z,hZ,hz⟩ := exists_ultrafilterDual_ideal_extending _
    (Ideal.finiteSet_isProper (I := ℕ) |>.pushforward e)
  have hcut : CutLaw T i Z :=
    ⟨hZ,hz _ ((Ideal.finiteSet ℕ).eventually_of_forall w.sites),fun t ht => hz _ (w.finalSeg t ht)⟩
  refine ⟨e,c,w,(hc 0).2.elim (fun h' => p.2.1.trans_eq h'.symm) (fun h' => he.trans_lt h'),
    fun n => ⟨?_,?_⟩,hrep⟩
  · exact (hc (n+1)).2.elim (fun h' => (hl n).trans_eq h'.symm)
      (fun h' => (finStep_lt_omegaStep _ _).le.trans (he.trans h'.le))
  · exact q.pure_le_terminal h.aleph h.size h.system hcut (w.stable Z hZ hz 0)
      (ha.trans (Nat.le_add_right a n)) (w.stable Z hZ hz (n+1))

end StrictBlockRise

section StrictBlockTransfer

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}
  {D : Set (Iio i)} {a d : ℕ} {S : Set (Point δ)}

/-- Any prescribed stationary S supplies the actual ladder entries.
The cut need not belong to S and the ladder need not be large for
the law used to construct it. -/
theorem FiniteRowClub.stationary_strict_ladders (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧ ∃ e c, StrictBlockLadder k S i a e c} := by
  let _ := Cardinal.noMaxOrder hd.aleph0_le
  let _ := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨T,hT,d,q⟩ := hf.trace_plateau hd hu hk hg hc hw h.system
    (stationary_inter_isClub hcf hS H.ambient)
  obtain ⟨a,ha,hs⟩ := q.countable_full_rows h H.ambient hd hf he hbad
  refine ⟨a,PcfProject.stationary_mono ?_ hs⟩
  rintro i ⟨hi,W,hW,τ,p⟩
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ T) hW.strict_limit)
  obtain ⟨e,c,w⟩ := p.strict_ladder h q ha hW hi
  have hsub : T ⊆ S := hT.trans inter_subset_left
  exact ⟨strictLimitPoints_mono hsub hW.strict_limit,hi,hc.singular hg hl hu (hk i),
    (hc.cof_eq_at hg hl).trans hi,e,c,w.monotone hsub⟩

end StrictBlockTransfer

end InfinitaryCombinatorics.PCF
