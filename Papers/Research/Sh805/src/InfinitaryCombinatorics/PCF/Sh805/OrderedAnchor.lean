import InfinitaryCombinatorics.PCF.Sh805.ClubDefectSquare
import InfinitaryCombinatorics.PCF.Sh805.OwnerLaws

/-!
# Every refinement of a split sum of inner ultra laws is induced by its projection
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

/-- Inner maximality is essential here. No maximality of the
refinement or the outer ideal is required. -/
theorem SplitLaw.ultra_refinement {I X : Type u} {L : Ideal I} {K : Ideal X}
    {D : I → Ideal X} {A : Set I} {π : X → I}
    (w : SplitLaw L D A π) (hv : ∀ j ∈ A, (D j).IsUltrafilterDual)
    (hle : (L.fubini D).Le K) :
    L.Le (K.pushforward π) ∧ K = (K.pushforward π).fubini D := by
  classical
  refine ⟨?_,?_⟩
  · rw [← w.project]
    exact Ideal.pushforward_mono hle π
  apply Ideal.ext
  intro P
  have he : (L.fubini D).Eventually (fun x => P x ↔ ¬ (D (π x)).Small P) := by
    apply (Ideal.fubini_eventually_iff L D _).mpr
    apply L.eventually_mono w.large
    intro j hj
    by_cases h : (D j).Small P
    · have ht : (D j).Eventually (fun x => ¬ P x) :=
        (D j).subset_small h (fun _ hx => not_not.mp hx)
      apply (D j).eventually_mono ((D j).eventually_and (w.cells j hj) ht)
      intro x hx
      rw [hx.1]
      exact iff_of_false hx.2 (not_not.mpr h)
    · have ht : (D j).Eventually P := ((hv j hj).small_or_compl_small _).resolve_left h
      apply (D j).eventually_mono ((D j).eventually_and (w.cells j hj) ht)
      intro x hx
      rw [hx.1]
      exact iff_of_true hx.2 h
  change K.Small P ↔ K.Small (fun x => ¬ (D (π x)).Small P)
  constructor
  · intro h
    apply K.subset_small (K.union_small h (hle _ he))
    intro x hx
    exact or_iff_not_imp_left.mpr fun hn hiff => hn (hiff.mpr hx)
  intro h
  apply K.subset_small (K.union_small h (hle _ he))
  intro x hx
  exact or_iff_not_imp_left.mpr fun hn hiff => hn (hiff.mp hx)

end InfinitaryCombinatorics.PCF

/-!
# Disjoint forward gaps selected before any owner law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}

/-- Owners are stationary. Their open right gaps are disjoint.
The inner laws live in those gaps and reflect all positive heights
back to the corresponding left endpoint. -/
structure OrderedGap (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (C E : Set (Point δ)) (d : ℕ)
    (y q : Point δ → Point δ) (V : Point δ → Ideal (Point δ)) : Prop where
  trace : TracePlateau k μ G C d
  owners : E ⊆ C
  stationary : PcfProject.Stationary E
  next : ∀ j, y j ∈ E ∧ j < y j ∧ ∀ t ∈ E, j < t → y j ≤ t
  cells : ∀ j ∈ E, ∀ l, j < l → l < y j → q l = j ∧ l ∉ E
  ultra : ∀ j, (V j).IsUltrafilterDual
  active : ∀ j ∈ E, CutLaw C (y j) (V j) ∧ RowAnchor μ G j (V j)

theorem strict_owner_gaps (hd : δ.IsRegular) (hs : PcfProject.Stationary E) :
    ∃ y q : Point δ → Point δ,
      (∀ j, y j ∈ E ∧ j < y j ∧ ∀ t ∈ E, j < t → y j ≤ t) ∧
      ∀ j ∈ E, ∀ l, j < l → l < y j → q l = j ∧ l ∉ E := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hn (j : Point δ) : ∃ t ∈ E, j < t ∧ ∀ u ∈ E, j < u → t ≤ u := by
    obtain ⟨l,hl⟩ := exists_gt j
    obtain ⟨u,hu,hle⟩ := stationary_isCofinal hs l
    obtain ⟨t,ht,hmin⟩ := wellFounded_lt.has_min {x ∈ E | j < x}
      ⟨u,hu,hl.trans_le hle⟩
    exact ⟨t,ht.1,ht.2,fun x hx hjx => le_of_not_gt (hmin x ⟨hx,hjx⟩)⟩
  choose y hy hy' hmin using hn
  let P (l j : Point δ) := j ∈ E ∧ j < l ∧ l < y j
  let q (l : Point δ) := if h : ∃ j, P l j then h.choose else l
  refine ⟨y,q,fun j => ⟨hy j,hy' j,hmin j⟩,?_⟩
  intro j hj l hjl hly
  refine ⟨?_,fun hl => hly.not_ge (hmin j l hl hjl)⟩
  have h : ∃ j, P l j := ⟨j,hj,hjl,hly⟩
  have hq₀ : q l = h.choose := dif_pos h
  rw [hq₀]
  obtain ⟨he,hl,hu⟩ := h.choose_spec
  exact le_antisymm
    (le_of_not_gt fun hj' => hly.not_ge ((hmin j _ he hj').trans hl.le))
    (le_of_not_gt fun hj' => hu.not_ge ((hmin _ _ hj hj').trans hjl.le))

end InfinitaryCombinatorics.PCF

/-!
# Actual stationary anchor gaps yield split ultra fibres
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}

theorem FiniteRowClub.stationary_gap_relay (hf : FiniteRowClub k μ)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < k i)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) (hS : PcfProject.Stationary S) :
    ∃ C ⊆ S, ∃ E d y q V, OrderedGap k μ G C E d y q V := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,hsub,d,ht⟩ := hf.trace_plateau hd hu hk hg hc hw hG hS
  obtain ⟨F,hF,ha⟩ := row_anchor_club hd hu hk hG ht.stationary ht.rows
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hs := stationary_inter_isClub (hco.trans_ne hu.ne') ht.stationary hF
  obtain ⟨y,q,hy,hq⟩ := strict_owner_gaps hd hs
  have hex (j) : ∃ L : Ideal (Point δ), L.IsUltrafilterDual ∧
      (j ∈ C ∩ F → CutLaw C (y j) L ∧ RowAnchor μ G j L) := by
    by_cases hj : j ∈ C ∩ F
    · obtain ⟨L,hL,hA⟩ := ha _ (hy j).1.2 j hj (hy j).2.1
      exact ⟨L,hL.ultra,fun _ => ⟨hL,hA⟩⟩
    exact ⟨_,Ideal.excludePoint_isUltrafilterDual j,fun h => (hj h).elim⟩
  choose V hv hz using hex
  exact ⟨C,hsub,C ∩ F,d,y,q,V,ht,inter_subset_left,hs,hy,hq,hv,hz⟩

theorem OrderedGap.inside (w : OrderedGap k μ G C E d y q V) (hj : j ∈ E) :
    (V j).Eventually fun l => l ∈ C ∧ j < l ∧ l < y j ∧ q l = j ∧ l ∉ E := by
  have h := (w.active j hj).1
  exact (V j).eventually_mono ((V j).eventually_and h.sites (h.finalSeg j (w.next j).2.1))
    fun l hl => ⟨hl.1.1,hl.2,hl.1.2,w.cells j hj l hl.2 hl.1.2⟩

theorem OrderedGap.split (w : OrderedGap k μ G C E d y q V)
    (hj : J.IsProper) (he : J.Eventually (· ∈ E)) : SplitLaw J V E q :=
  ⟨hj,he,fun j _ => (w.ultra j).1,fun j h =>
    (V j).eventually_mono (w.inside h) fun _ hl => hl.2.2.2.1⟩

theorem OrderedGap.refine (w : OrderedGap k μ G C E d y q V)
    (hj : J.IsProper) (he : J.Eventually (· ∈ E)) (hle : (J.fubini V).Le U) :
    J.Le (U.pushforward q) ∧ U = (U.pushforward q).fubini V :=
  (w.split hj he).ultra_refinement (fun j _ => w.ultra j) hle

end InfinitaryCombinatorics.PCF

/-!
# Owner-dependent generator tests, including the terminal address
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}

theorem OrderedGap.lift_test (w : OrderedGap k μ G C E d y q V)
    (ha : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) (hj : j ∈ E) (hτ : τ < μ)
    (n : ℕ) (he : (V j).Eventually fun l => (l,n) ∈ G τ) : (j,n) ∈ G τ := by
  obtain ⟨hV,hA⟩ := w.active j hj
  cases n with
  | zero => exact hA.terminal ha hw hG w.trace hV hτ he
  | succ n => exact hA n τ hτ he

/-- Even the height and the generator being tested may vary with
the owner. Neither is allowed to vary freely inside its gap. -/
theorem OrderedGap.pointwise (w : OrderedGap k μ G C E d y q V)
    (ha : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) (he : J.Eventually (· ∈ E))
    (r : Point δ → ℕ) (b : Point δ → Cardinal.{u}) :
    (J.fubini V).Eventually fun l =>
      b (q l) < μ → (l,r (q l)) ∈ G (b (q l)) → (q l,r (q l)) ∈ G (b (q l)) := by
  classical
  apply (Ideal.fubini_eventually_iff J V _).mpr
  apply J.eventually_mono he
  intro j hj
  by_cases h : (V j).Eventually fun l => (l,r j) ∈ G (b j)
  · apply (V j).eventually_mono (w.inside hj)
    intro l hl
    rw [hl.2.2.2.1]
    exact fun hb _ => w.lift_test ha hw hG hj hb _ h
  have hs : (V j).Small (fun l => (l,r j) ∈ G (b j)) :=
    ((w.ultra j).small_or_compl_small _).resolve_right h
  have ht : (V j).Eventually fun l => (l,r j) ∉ G (b j) :=
    (V j).subset_small hs (fun _ hx => not_not.mp hx)
  apply (V j).eventually_mono ((V j).eventually_and (w.inside hj) ht)
  intro l hl
  rw [hl.1.2.2.2.1]
  exact fun _ h' => (hl.2 h').elim

theorem OrderedGap.transfer (w : OrderedGap k μ G C E d y q V)
    (ha : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) (he : J.Eventually (· ∈ E))
    (hle : (J.fubini V).Le U) (hτ : τ < μ)
    (h : U.Eventually fun l => (l,r (q l)) ∈ G τ) :
    (U.pushforward q).Eventually fun j => (j,r j) ∈ G τ := by
  have hp : U.Eventually (fun l => τ < μ → (l,r (q l)) ∈ G τ → (q l,r (q l)) ∈ G τ) :=
    hle _ (w.pointwise ha hw hG he r (fun _ => τ))
  exact U.eventually_mono (U.eventually_and hp h) fun _ hl => hl.1 hτ hl.2

end InfinitaryCombinatorics.PCF

/-!
# Owner values exclude every lower actual generator on a forward gap
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}

/-- The height at a raw station is the height chosen by its
owner. Zero is the terminal row; positive numbers are literal
finite successor heights. -/
theorem OrderedGap.raw_lower (w : OrderedGap k μ G C E d y q V)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) (he : J.Eventually (· ∈ E))
    (hu : U.IsProper) (hle : (J.fubini V).Le U)
    (ht : HasTrueCofinality (frame (fun j => horizontalRow k (r j) j)
      (U.pushforward q)) (length ν))
    (hτ : τ < μ) (hlt : τ < ν) :
    U.Eventually fun l => (l,r (q l)) ∉ G τ := by
  have hi (p : Point δ × ℕ) : #(Point δ) < rowArray k p :=
    (hp p.1).trans (base_lt_horizontalRow k p.2 p.1)
  have hn := ((hG.readout_iff (rowArray_regular ha) (rowArray_progressive ha hp)
    hi (hu.pushforward q) (fun j => (j,r j))).mp ht).2 τ hlt
  have h : U.Eventually (fun l => τ < μ → (l,r (q l)) ∈ G τ → (q l,r (q l)) ∈ G τ) :=
    hle _ (w.pointwise ha hw hG he r (fun _ => τ))
  have hm : U.Eventually (fun l => (q l,r (q l)) ∉ G τ) := hn
  exact U.eventually_mono (U.eventually_and h hm) fun _ hl hz => hl.2 (hl.1 hτ hz)

/-- If the owner really reads a value below the ambient cutoff,
a single positive test is necessary and sufficient for its
reproduction on the full refined law. The negatives are automatic. -/
theorem OrderedGap.common_iff (w : OrderedGap k μ G C E d y q V)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) (he : J.Eventually (· ∈ E))
    (hu : U.IsProper) (hle : (J.fubini V).Le U)
    (ht : HasTrueCofinality (frame (fun j => horizontalRow k (r j) j)
      (U.pushforward q)) (length ν)) (hn : ν ≤ μ) :
    HasTrueCofinality (frame (fun l => horizontalRow k (r (q l)) l) U) (length ν) ↔
      U.Eventually (fun l => (l,r (q l)) ∈ G ν) := by
  have hi (p : Point δ × ℕ) : #(Point δ) < rowArray k p :=
    (hp p.1).trans (base_lt_horizontalRow k p.2 p.1)
  have h := hG.readout_iff (τ := ν) (rowArray_regular ha) (rowArray_progressive ha hp)
    hi hu (fun l => (l,r (q l)))
  exact ⟨fun ht' => (h.mp ht').1,fun hh => h.mpr ⟨hh,
    fun _ hlt => w.raw_lower ha hp hw hG he hu hle ht (hlt.trans_le hn) hlt⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# Same-law order from the full original row table
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}

theorem OrderedGap.owner_compare (w : OrderedGap k μ G C E d y q V)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) (he : J.Eventually (· ∈ E))
    (hu : U.IsProper) (hle : (J.fubini V).Le U)
    (ht : HasTrueCofinality (frame (fun j => horizontalRow k (r j) j)
      (U.pushforward q)) (length ν))
    (hh : HasTrueCofinality (frame (fun l => horizontalRow k (r (q l)) l) U)
      (length τ)) : min ν μ ≤ τ := by
  by_contra! h
  have hi (p : Point δ × ℕ) : #(Point δ) < rowArray k p :=
    (hp p.1).trans (base_lt_horizontalRow k p.2 p.1)
  have hm := ((hG.readout_iff (rowArray_regular ha) (rowArray_progressive ha hp)
    hi hu (fun l => (l,r (q l)))).mp hh).1
  have hn := w.raw_lower ha hp hw hG he hu hle ht (lt_min_iff.mp h).2 (lt_min_iff.mp h).1
  exact hu.not_eventually_of_forall_not (fun _ hl => hl.2 hl.1) (U.eventually_and hm hn)

/-- The new stations stay in the original source set below the
same cut, miss every owner, and move strictly to the right. -/
theorem OrderedGap.stations (w : OrderedGap k μ G C E d y q V)
    (hi : i ∈ StrictLimitPoints E) (he : J.Eventually (· ∈ (E ∩ Iio i : Set (Point δ))))
    (hle : (J.fubini V).Le U) :
    U.Eventually fun l => q l ∈ E ∧ q l < l ∧ l < i ∧ l ∈ C ∧ l ∉ E := by
  apply hle
  apply (Ideal.fubini_eventually_iff J V _).mpr
  apply J.eventually_mono he
  intro j hj
  obtain ⟨t,ht,hjt,hti⟩ := hi.2 _ hj.2
  have hy := ((w.next j).2.2 t ht hjt).trans_lt hti
  apply (V j).eventually_mono (w.inside hj.1)
  intro l hl
  rw [hl.2.2.2.1]
  exact ⟨hj.1,hl.2.1,hl.2.2.1.trans hy,hl.1,hl.2.2.2.2⟩

end InfinitaryCombinatorics.PCF

/-!
# Forward comparison on every actual refinement, before choosing the owner height
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}

/-- A true value fixed on the original owner law persists on
the projection, and bounds every actual readout on the lifted row
up to the ambient cutoff. -/
theorem OrderedGap.ordered (w : OrderedGap k μ G C E d y q V)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) (hj : J.IsProper) (he : J.Eventually (· ∈ E))
    (hu : U.IsProper) (hle : (J.fubini V).Le U)
    (ht : HasTrueCofinality (frame (fun j => horizontalRow k (r j) j) J) (length ν)) :
    HasTrueCofinality (frame (fun j => horizontalRow k (r j) j)
      (U.pushforward q)) (length ν) ∧
    (∀ τ, HasTrueCofinality (frame (fun l => horizontalRow k (r (q l)) l) U)
      (length τ) → min ν μ ≤ τ) ∧
    (ν ≤ μ → (HasTrueCofinality (frame (fun l => horizontalRow k (r (q l)) l) U)
      (length ν) ↔ U.Eventually fun l => (l,r (q l)) ∈ G ν)) := by
  have hi (p : Point δ × ℕ) : #(Point δ) < rowArray k p :=
    (hp p.1).trans (base_lt_horizontalRow k p.2 p.1)
  have hp' := (w.refine hj he hle).1
  have hz := hG.readout_iff (τ := ν) (rowArray_regular ha) (rowArray_progressive ha hp)
    hi (hu.pushforward q) (fun j => (j,r j))
  obtain ⟨hm,hn⟩ := (hG.readout_iff (rowArray_regular ha) (rowArray_progressive ha hp)
    hi hj (fun j => (j,r j))).mp ht
  have h := hz.mpr ⟨hp' _ hm,fun x hx => hp' _ (hn x hx)⟩
  exact ⟨h,fun _ => w.owner_compare (r := r) ha hp hw hG he hu hle h,
    w.common_iff (r := r) ha hp hw hG he hu hle h⟩

end InfinitaryCombinatorics.PCF
