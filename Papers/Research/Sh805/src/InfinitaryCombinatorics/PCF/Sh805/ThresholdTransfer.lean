import InfinitaryCombinatorics.PCF.Sh805.NarrowPanelTrace
import InfinitaryCombinatorics.PCF.Sh805.WallTransfer

/-!
# Height sums with independently chosen original row laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}

def switchedRows (a : ℕ) (V : ULift.{u} ℕ → Ideal (Point δ)) (n : ULift.{u} ℕ) :=
  heightSlice (V n) ⟨a+n.down⟩

theorem switchedRows.ultra (hv : ∀ n, (V n).IsUltrafilterDual) (a : ℕ) (n) :
    (switchedRows a V n).IsUltrafilterDual := (hv n).pushforward _

theorem FreeHeights.switched (hl : FreeHeights L) (he : ∀ n, K.Le (V n)) (a : ℕ) :
    (rowRectangle K).Le (L.fubini (switchedRows a V)) := by
  rintro T ⟨b,hb⟩
  apply L.eventually_mono (hl.tail b)
  intro n hn
  exact (V n).subset_small
    (he n _ hb : (V n).Eventually fun j => ∀ m > b, ¬ T (j,m))
    fun _ hx hh => hh _ (by omega : b < a+n.down+1) hx

/-- Quantifiers matter: each height may choose its own adversarial
extension. This step would be false if one fixed inner law were used. -/
theorem switchedRows.descend {Y A : Type u} {D : Ideal Y} {J : Ideal A}
    (hj : J.IsProper) (P : Y → A → Prop)
    (hall : ∀ W : Y → Ideal A, (∀ y, (W y).IsUltrafilterDual) →
      (∀ y, J.Le (W y)) → D.Eventually fun y => (W y).Eventually (P y)) :
    D.Eventually fun y => J.Eventually (P y) := by
  classical
  have hh (y : Y) : ∃ W : Ideal A, W.IsUltrafilterDual ∧ J.Le W ∧
      (W.Eventually (P y) → J.Eventually (P y)) := by
    by_cases he : J.Eventually (P y)
    · obtain ⟨W,hw,hl⟩ := exists_ultrafilterDual_ideal_extending _ hj
      exact ⟨W,hw,hl,fun _ => he⟩
    obtain ⟨W,hw,hl,hm⟩ := (SetIdeal.positive_iff_ultra J {j | ¬ P y j}).mp he
    exact ⟨W,hw,hl,fun ht => (hw.1.not_eventually_false
      (W.eventually_mono (W.eventually_and hm ht) fun _ h => h.1 h.2)).elim⟩
  choose W hw hl hh' using hh
  exact D.eventually_mono (hall W hw hl) hh'

theorem FirstGapLadder.switched_read (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hl : FreeHeights L)
    (ht : HasTrueCofinality (frame (fun n : ULift.{u} ℕ => c (n.down+1)) L) (length ν))
    (hv : ∀ n, (V n).IsUltrafilterDual)
    (he : ∀ n, ((Ideal.finiteSet ℕ).pushforward e).Le (V n)) :
    HasTrueCofinality (frame (rowArray k) (L.fubini (switchedRows a V))) (length ν) := by
  have ha (z : Point δ × ℕ) : #(ULift.{u} ℕ) < rowArray k z := by
    rw [mk_uLift,mk_nat,lift_aleph0]
    exact (h.aleph z.1).trans_lt (base_lt_horizontalRow k z.2 z.1)
  refine fubini_tcf (rowArray_regular h.aleph) ha _ (switchedRows.ultra hv a) ?_ hl.ultra ht
  intro n
  exact (raw_height_iff h.aleph h.size (hv n) (fun _ => a+n.down) _).mpr
    (p.stable _ (hv n) (he n) (n.down+1))

end InfinitaryCombinatorics.PCF

/-!
# One intrinsic minimum of the actual fixed row values
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}

def lateValues (c : ℕ → Cardinal.{u}) : Set Cardinal.{u} :=
  {ξ | ∃ L : Ideal (ULift.{u} ℕ), FreeHeights L ∧
    HasTrueCofinality (frame (fun n => c (n.down+1)) L) (length ξ)}

theorem FirstGapLadder.late_regular (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (n : ULift.{u} ℕ) : (c (n.down+1)).IsRegular :=
  true_length_regular (fun j => rowArray_regular h.aleph (j,aboveSlot a (n.down+1) j))
    (Ideal.finiteSet_isProper.pushforward e) (p.actual (n.down+1))

theorem FirstGapLadder.late_width (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (n : ULift.{u} ℕ) : #(ULift.{u} ℕ) < c (n.down+1) := by
  rw [mk_uLift,mk_nat,lift_aleph0]
  exact ((h.aleph t).trans_lt (lt_finStep_succ _ _)).trans_le (p.lower _)

theorem FirstGapLadder.late_minimum (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) : ∃ σ, IsLeast (lateValues c) σ := by
  have hp : (heightFr.{u} univ).IsProper :=
    heightFr_proper (fun n => ⟨n,mem_univ _,le_rfl⟩)
  obtain ⟨D,hd,hl⟩ := exists_ultrafilterDual_ideal_extending _ hp
  obtain ⟨ξ,_,ht⟩ := ultra_tcf_indexed (p.late_regular h) hd
  obtain ⟨η,hη,hmin⟩ := Cardinal.lt_wf.has_min (lateValues c)
    ⟨ξ,D,freeHeights_of_extends hd hl,ht⟩
  exact ⟨η,hη,fun x hx => le_of_not_gt (hmin x hx)⟩

/-- All late readings transfer to the rectangle over *each* prescribed
station ideal. In general this inclusion need not be an equality. -/
theorem FirstGapLadder.late_subset (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    lateValues c ⊆ rectangleValues k K := by
  rintro ξ ⟨L,hl,ht⟩
  obtain ⟨W,hw,hw'⟩ := exists_ultrafilterDual_ideal_extending _ hj
  let V (_ : ULift.{u} ℕ) := W
  have hv (n) : (V n).IsUltrafilterDual := hw
  exact ⟨_,hl.ultra.fubini _ (switchedRows.ultra hv a),
    hl.switched (fun _ => hw') a,p.switched_read h hl ht hv (fun _ => Ideal.le_trans he hw')⟩

end InfinitaryCombinatorics.PCF

/-!
# The threshold lives between the true receiver and terminal readings
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}

theorem FirstGapLadder.receiver_le_late (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hv : ν ∈ lateValues c) : horizontalRow k 0 t ≤ ν := by
  obtain ⟨D,hd,ht⟩ := hv
  have hr := p.late_regular h
  have hp := p.late_width h
  have hv' := true_length_regular hr hd.ultra.1 ht
  apply Order.succ_le_of_lt
  by_contra! hn
  have hl := hn.lt_of_ne fun he => (omegaStep_singular (h.aleph t)).not_isRegular (he ▸ hv')
  obtain ⟨b,hb⟩ := below_omegaStep hl
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  have hh := ultra_generator hr hp (hB.generates ν) hd.ultra ht
  exact hh (D.subset_small (hd.tail b) fun m hm h' =>
    (hb.trans_le (((finStep_strictMono (k t)).monotone
      (Nat.succ_le_succ (h'.trans (Nat.le_add_left _ _)))).trans (p.lower m.down))).not_ge
      ((hB.generates ν).le hr hm))

structure RowThreshold (k : Point δ → Cardinal.{u}) (t : Point δ)
    (c : ℕ → Cardinal.{u}) (σ : Cardinal.{u}) : Prop where
  least : IsLeast (lateValues c) σ
  receiver : horizontalRow k 0 t ≤ σ
  upper : ∀ ν ∈ lateValues c, ν ≤ c 0

theorem FirstGapLadder.threshold (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hs : TracePlateau k μ G S d) :
    ∃ σ, RowThreshold k t c σ := by
  obtain ⟨σ,hσ⟩ := p.late_minimum h
  have hj := Ideal.finiteSet_isProper.pushforward e
  obtain ⟨ρ,_,q⟩ := p.rectangle_floor h hs hj (fun _ h' => h')
  exact ⟨σ,hσ,p.receiver_le_late h hσ.1,
    fun _ hv => q.upper _ (p.late_subset h hj (fun _ h' => h') hv)⟩

theorem RectangleFloor.le_threshold (q : RectangleFloor k K ρ (c 0))
    (h : CutRowData k μ G C) (p : FirstGapLadder k μ S i t a e c)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (z : RowThreshold k t c σ) :
    ρ ≤ σ := q.minimum.2 (p.late_subset h q.proper he z.least.1)

end InfinitaryCombinatorics.PCF

/-!
# A single row-adaptive Fubini test gives both signs on the original ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}

theorem FirstGapLadder.switched_screen (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hl : FreeHeights L)
    (ht : HasTrueCofinality (frame (fun n : ULift.{u} ℕ => c (n.down+1)) L) (length ν)) :
    L.Eventually (fun n => ((Ideal.finiteSet ℕ).pushforward e).Eventually
      fun j => (j,a+n.down+1) ∈ G ν) ∧
    ∀ ξ < ν, L.Eventually (fun n => ((Ideal.finiteSet ℕ).pushforward e).Eventually
      fun j => (j,a+n.down+1) ∉ G ξ) := by
  have hj := Ideal.finiteSet_isProper.pushforward e
  constructor
  · apply switchedRows.descend hj
    intro W hw he
    have hu := hl.ultra.fubini _ (switchedRows.ultra hw a)
    have hh := ultra_generator (rowArray_regular h.aleph) (rowArray_progressive h.aleph h.size)
      (h.system.generates ν) hu (p.switched_read h hl ht hw he)
    exact (hu.small_or_compl_small _).resolve_left hh
  intro ξ hξ
  apply switchedRows.descend hj
  intro W hw he
  have hu := hl.ultra.fubini _ (switchedRows.ultra hw a)
  have hm : (L.fubini (switchedRows a W)).Small (· ∈ (G ξ)) :=
    (hu.small_iff_not_eventually _).mpr fun hi =>
      hξ.not_ge (h.system.tcf_le_of_mem hu (p.switched_read h hl ht hw he) hi)
  exact (L.fubini (switchedRows a W)).subset_small hm fun _ hh => not_not.mp hh

theorem RowThreshold.misses (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) (hρ : ρ < σ) :
    ∃ b, ∀ m ≥ b, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => (j,m+1) ∉ G ρ := by
  have hh : (heightFr.{u} univ).Eventually (fun n => ((Ideal.finiteSet ℕ).pushforward e).Eventually
      fun j => (j,a+n.down+1) ∉ G ρ) := by
    apply heightSlab.descend
    intro D hd he
    obtain ⟨ξ,_,ht⟩ := ultra_tcf_indexed (p.late_regular h) hd
    have hf := freeHeights_of_extends hd he
    exact (p.switched_screen h hf ht).2 _ (hρ.trans_le (z.least.2 ⟨D,hf,ht⟩))
  obtain ⟨b,hb⟩ := hh
  refine ⟨a+b,fun m hm => ?_⟩
  have hh' := not_not.mp (hb (m-a) (by omega) (mem_univ _))
  simpa only [Nat.add_sub_of_le (show a ≤ m by omega)] using hh'

def thresholdHeights (e : ℕ → Point δ) (a : ℕ) (H : Set (Point δ × ℕ)) : Set ℕ :=
  {n | ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => (j,a+n+1) ∈ H}

theorem RowThreshold.cofinal (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) :
    IsCofinal (thresholdHeights e a (G σ)) := by
  obtain ⟨D,hd,ht⟩ := z.least.1
  have hh := (p.switched_screen h hd ht).1
  intro n
  by_contra hn
  exact hd.ultra.1.not_eventually_false
    (D.eventually_mono (D.eventually_and hh (hd.tail n))
      fun y hy => hn ⟨y.down,hy.1,hy.2⟩)

end InfinitaryCombinatorics.PCF

/-!
# A full cofinal set of original heights attains the threshold modulo finite
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}

theorem RowThreshold.spectrum (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) :
    SpectralTrace (fun n : ULift.{u} ℕ => c (n.down+1))
      (heightFr (thresholdHeights e a (G σ))) σ σ := by
  let Z := thresholdHeights e a (G σ)
  have hj := Ideal.finiteSet_isProper.pushforward e
  obtain ⟨W,hw,he⟩ := exists_ultrafilterDual_ideal_extending _ hj
  let V (_ : ULift.{u} ℕ) := W
  have hv (n) : (V n).IsUltrafilterDual := hw
  have hz (D : Ideal (ULift.{u} ℕ)) (hd : D.IsUltrafilterDual) (hl : (heightFr Z).Le D)
      (ξ) (ht : HasTrueCofinality (frame (fun n : ULift.{u} ℕ => c (n.down+1)) D)
        (length ξ)) : σ ≤ ξ ∧ ξ ≤ σ := by
    have hf := freeHeights_of_extends hd hl
    have hm : D.Eventually fun m => m.down ∈ Z := hl _ ⟨0,fun _ _ hy hn => hn hy⟩
    have hmem : (D.fubini (switchedRows a V)).Eventually (· ∈ (G σ)) :=
      D.eventually_mono (Q := fun y => (switchedRows a V y).Eventually (· ∈ (G σ))) hm
        fun _ hy => he _ hy
    exact ⟨z.least.2 ⟨D,hf,ht⟩,h.system.tcf_le_of_mem
      (hd.fubini _ (switchedRows.ultra hv a)) (p.switched_read h hf ht hv (fun _ => he)) hmem⟩
  refine ⟨hz,fun _ => ?_⟩
  apply tcf_of_all_extensions (p.late_regular h) (p.late_width h) (heightFr_proper (z.cofinal p h))
  intro D hd hl
  obtain ⟨ξ,_,ht⟩ := ultra_tcf_indexed (p.late_regular h) hd
  obtain ⟨hl',hu'⟩ := hz D hd hl ξ ht
  exact (le_antisymm hu' hl') ▸ ht

/-- Independence from the particular system of generators is built
into the least reading. Only the witnessing set of heights can vary. -/
theorem RowThreshold.frechet (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) :
    ∃ Z : Set ℕ, IsCofinal Z ∧
      HasTrueCofinality (frame (fun n : ULift.{u} ℕ => c (n.down+1)) (heightFr Z)) (length σ) :=
  ⟨_,z.cofinal p h,(z.spectrum p h).2 rfl⟩

end InfinitaryCombinatorics.PCF

/-!
# Below the common threshold both exterior jumps are forced
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}

theorem RectangleFloor.threshold_dip (q : RectangleFloor k K ρ (c 0))
    (z : RowThreshold k t c σ) (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (hρ : ρ < σ) :
    FloorDip k K ρ (c 0) := by
  rcases lt_or_ge ρ (horizontalRow k 0 t) with hl|_
  · exact q.dip h p he hl
  obtain ⟨b,hb⟩ := z.misses p h hρ
  let R := floorSites (G ρ) b
  let J := K.localize (· ∈ R)
  have hj : J.IsProper := q.domain h b
  have hkj : K.Le J := K.le_localize (· ∈ R)
  have hl := Ideal.le_trans he hkj
  have hm : J.Eventually (· ∈ R) := K.subset_small K.empty_small fun _ hh => hh.1 hh.2
  obtain ⟨f,hf,hh⟩ := first_floor_hit hm (fun m h' => hl _ (hb m h'))
  have hz := p.floor_ends h hl (hρ.trans_le (z.upper _ z.least.1))
  obtain ⟨g,hg,hw⟩ := divergent_last_fibre (D := fun j n => (j,n+1) ∈ G ρ) hz
    (J.eventually_mono hh fun _ hx => hx.1) hf
  refine ⟨R,f,g,(K.localize_isProper_iff (· ∈ R)).mp hj,?_,q.left_wall h hj hkj hf hh,
    q.right_wall h hj hkj hg hw⟩
  exact J.eventually_mono (J.eventually_and hh hw) fun j hx =>
    le_of_not_gt fun hn => hx.2.2 _ hn hx.1.1

/-- At the horizontal minimum itself unboundedly many late rows
suffice. The whole set of late rows need not have one tcf. -/
theorem RectangleFloor.threshold_wall (q : RectangleFloor k K σ (c 0))
    (z : RowThreshold k t c σ) (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (ht : σ < c 0) :
    ∃ g, FloorWall k K σ (c 0) true g := by
  have hf := p.floor_ends h he ht
  have hh (n : ℕ) : K.Eventually fun j => ∃ m ≥ n, (j,m+1) ∈ G σ := by
    obtain ⟨m,hm,hn⟩ := z.cofinal p h n
    exact K.eventually_mono (he _ hm : K.Eventually fun j => (j,a+m+1) ∈ G σ)
      fun _ h' => ⟨a+m,hn.trans (Nat.le_add_left _ _),h'⟩
  obtain ⟨f,hd,hm⟩ := divergent_graph_of_rectangular_hit hh hf
  obtain ⟨g,hg,hw⟩ := divergent_last_fibre (D := fun j n => (j,n+1) ∈ G σ) hf hm hd
  exact ⟨g,q.right_wall h q.proper (fun _ h' => h') hg hw⟩

end InfinitaryCombinatorics.PCF

/-!
# A trichotomy over every prescribed station ideal, including the unanchored case
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}

/-- The threshold depends only on the fixed-height readings, not on K. -/
def ThresholdStage (k : Point δ → Cardinal.{u}) (i : Point δ)
    (K : Ideal (Point δ)) (σ τ : Cardinal.{u}) : Prop :=
  (∃ ρ, k i < ρ ∧ ρ < σ ∧ RectangleFloor k K ρ τ ∧ FloorDip k K ρ τ) ∨
  (σ = τ ∧ HasTrueCofinality (frame (rowArray k) (rowRectangle K)) (length τ)) ∨
  (σ < τ ∧ RectangleFloor k K σ τ ∧ ∃ g, FloorWall k K σ τ true g)

theorem RowThreshold.stage (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hs : TracePlateau k μ G S d) (hj : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    ThresholdStage k i K σ (c 0) := by
  obtain ⟨ρ,hρ,q⟩ := p.rectangle_floor h hs hj he
  rcases (q.le_threshold h p he z).lt_or_eq with hl|hl
  · exact Or.inl ⟨ρ,hρ,hl,q,q.threshold_dip z p h he hl⟩
  subst ρ
  rcases (z.upper _ z.least.1).lt_or_eq with ht|ht
  · exact Or.inr (Or.inr ⟨ht,q,q.threshold_wall z p h he ht⟩)
  exact Or.inr (Or.inl ⟨ht,q.full h ht⟩)

theorem RowThreshold.eq_of_block (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hb : SlopeBlock k t a c) : σ = horizontalRow k 0 t := by
  have hj := Ideal.finiteSet_isProper.pushforward e
  obtain ⟨b,hb'⟩ := p.floor_enters h (K := (Ideal.finiteSet ℕ).pushforward e) (fun _ h' => h') hb
  refine le_antisymm (le_of_not_gt fun hh => ?_) z.receiver
  obtain ⟨d,hd⟩ := z.misses p h hh
  exact hj.not_eventually_false
    (((Ideal.finiteSet ℕ).pushforward e).eventually_mono
      (((Ideal.finiteSet ℕ).pushforward e).eventually_and
        (hb' (max b d) (le_max_left _ _)) (hd _ (le_max_right _ _))) fun _ hx => hx.2 hx.1)

end InfinitaryCombinatorics.PCF

/-!
# A direct same-law consumer, with no exchange of the two Fubini limits
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}

def ThresholdResponse (k : Point δ → Cardinal.{u}) (i : Point δ)
    (U : Ideal (Point δ)) (σ τ : Cardinal.{u}) : Prop :=
  (σ = τ ∧ HasTrueCofinality (frame (rowArray k) (rowRectangle U)) (length τ)) ∨
  ∃ (ρ ζ : Cardinal.{u}) (g : Point δ → ℕ), k i < ρ ∧ ρ ≤ σ ∧ ρ < ζ ∧ ζ ≤ τ ∧
    HeightDiverges U g ∧ HasTrueCofinality (frame (pairedRow k g) U) (length ρ) ∧
    HasTrueCofinality (frame (pairedRow k (fun j => g j+1)) U) (length ζ) ∧
    (ρ < σ → ∃ (ξ : Cardinal.{u}) (f : Point δ → ℕ),
      ρ < ξ ∧ ξ ≤ τ ∧ HeightDiverges U f ∧ (U.Eventually fun j => f j ≤ g j) ∧
      HasTrueCofinality (frame (pairedRow k (fun j => f j-1)) U) (length ξ) ∧
      HasTrueCofinality (frame (pairedRow k f) U) (length ρ))

theorem ThresholdStage.response (z : ThresholdStage k i U σ τ) (hu : U.IsUltrafilterDual)
    (hi : k i < σ) : ThresholdResponse k i U σ τ := by
  rcases z with ⟨ρ,hρ,hl,_,hd⟩|hh|⟨_,_,g,hg⟩
  · obtain ⟨f,g,hf,hg,hfg,ht,ht',ξ,ζ,hξ,hξ',hζ,hζ',h₁,h₂⟩ := hd.adjacent hu
    exact Or.inr ⟨ρ,ζ,g,hρ,hl.le,hζ,hζ',hg,ht',h₂,fun _ => ⟨ξ,f,hξ,hξ',hf,hfg,h₁,ht⟩⟩
  · exact Or.inl hh
  obtain ⟨ζ,hζ,hζ',ht⟩ := hg.next hu (fun _ h => h)
  exact Or.inr ⟨σ,ζ,g,hi,le_rfl,hζ,hζ',hg.diverges,hg.scale,ht,
    fun hσ => (lt_irrefl _ hσ).elim⟩

/-- If a prescribed ideal does not have a rectangular scale at the
terminal value, some extending law must see a strict up-jump. -/
theorem ThresholdStage.upward (z : ThresholdStage k i K σ τ)
    (hne : ¬ HasTrueCofinality (frame (rowArray k) (rowRectangle K)) (length τ))
    (hi : k i < σ) (hk : ∀ j, ℵ₀ ≤ k j) :
    ∃ (V : Ideal (Point δ)) (ρ ζ : Cardinal.{u}) (g : Point δ → ℕ),
      V.IsUltrafilterDual ∧ K.Le V ∧ k i < ρ ∧ ρ ≤ σ ∧ ρ < ζ ∧ ζ ≤ τ ∧ HeightDiverges V g ∧
      HasTrueCofinality (frame (pairedRow k g) V) (length ρ) ∧
      HasTrueCofinality (frame (pairedRow k (fun j => g j+1)) V) (length ζ) := by
  have hh {J : Ideal (Point δ)} {ρ : Cardinal.{u}} {g : Point δ → ℕ}
      (he : K.Le J) (hρ : k i < ρ) (hl : ρ ≤ σ) (hw : FloorWall k J ρ τ true g) :
      ∃ (V : Ideal (Point δ)) (ζ : Cardinal.{u}),
        V.IsUltrafilterDual ∧ K.Le V ∧ k i < ρ ∧ ρ ≤ σ ∧ ρ < ζ ∧ ζ ≤ τ ∧ HeightDiverges V g ∧
        HasTrueCofinality (frame (pairedRow k g) V) (length ρ) ∧
        HasTrueCofinality (frame (pairedRow k (fun j => g j+1)) V) (length ζ) := by
    obtain ⟨V,hv,hj⟩ := exists_ultrafilterDual_ideal_extending _ hw.proper
    obtain ⟨ζ,hζ,hζ',ht⟩ := hw.next hv hj
    exact ⟨V,ζ,hv,Ideal.le_trans he hj,hρ,hl,hζ,hζ',fun n => hj _ (hw.diverges n),
      hw.read hk hv.1 hj,ht⟩
  rcases z with ⟨ρ,hρ,hl,_,R,_,g,_,_,_,hw⟩|ht|⟨_,_,g,hw⟩
  · obtain ⟨V,ζ,hV⟩ := hh (K.le_localize (· ∈ R)) hρ hl.le hw
    exact ⟨V,ρ,ζ,g,hV⟩
  · exact (hne ht.2).elim
  obtain ⟨V,ζ,hV⟩ := hh (fun _ h => h) hi le_rfl hw
  exact ⟨V,σ,ζ,g,hV⟩

end InfinitaryCombinatorics.PCF

/-!
# Sh:805, Theorem 2.7: unanchored common threshold on the original ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}

/-- The minimum horizontal reading is fixed before the test ideal.
No single receiver address or eventual stability of its block is needed. -/
theorem FiniteRowClub.stationary_threshold (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c σ, horizontalRow k 0 t < μ ∧ FirstGapLadder k μ S i t a e c ∧
          (∀ m, (k (e m)).IsSingular) ∧ (GapAnchor k t a c ∨ GapCutOmission k i t a e c) ∧
          k i < σ ∧ RowThreshold k t c σ ∧
          (SlopeBlock k t a c → σ = horizontalRow k 0 t) ∧
          (∃ Z : Set ℕ, IsCofinal Z ∧ HasTrueCofinality
            (frame (fun n : ULift.{u} ℕ => c (n.down+1)) (heightFr Z)) (length σ)) ∧
          (∀ K : Ideal (Point δ), K.IsProper → ((Ideal.finiteSet ℕ).pushforward e).Le K →
            ThresholdStage k i K σ (c 0)) ∧
          ∀ U : Ideal (Point δ), U.IsUltrafilterDual → ((Ideal.finiteSet ℕ).pushforward e).Le U →
            ThresholdResponse k i U σ (c 0)} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨T,ht,_,hs⟩ := hf.trace_plateau hd hu hk hg hc hw h.system hS
  obtain ⟨a,ha⟩ := hf.stationary_scale_rigidity hm hd hu hk hb hg hc he hw hbad hs.stationary
  refine ⟨a,PcfProject.stationary_mono ?_ ha⟩
  rintro i ⟨hi,hi',hik,hcf,t,e,c,hl,p,_,hsing,hr⟩
  obtain ⟨σ,z⟩ := p.threshold h hs
  have hiσ := ((hg p.later).trans (base_lt_horizontalRow k 0 t)).trans_le z.receiver
  exact ⟨strictLimitPoints_mono ht hi,hi',hik,hcf,t,e,c,σ,hl,
    ⟨p.toStrictBlockLadder.monotone ht,p.later,p.first,p.address,p.lower,p.large⟩,
    hsing,hr,hiσ,z,z.eq_of_block p h,z.frechet p h,fun _ hj hj' => z.stage p h hs hj hj',
    fun _ hv hj => (z.stage p h hs hv.1 hj).response hv hiσ⟩

end InfinitaryCombinatorics.PCF
