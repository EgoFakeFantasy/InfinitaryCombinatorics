import InfinitaryCombinatorics.PCF.Sh805.CanonicalSelfRows
import InfinitaryCombinatorics.PCF.Sh805.NarrowPanelTrace

/-!
# A common nested grid of pure-row generators
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
structure PeakGeneratorGrid (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (H : Set (Point δ)) (p : ℕ → ℕ) : Prop where
  stationary : PcfProject.Stationary H
  system : JechSystem (rowArray k) G
  grows : ∀ n, n < p n
  tail : ∀ j ∈ H, ∀ n, (j,p n + 1) ∈ G (horizontalRow k 0 j)
  rows : ∀ n, ∀ ν < μ, OnSupport (pairedRow k (fun _ => n)) H ν →
    ν ∈ range (pairedRow k (fun _ => n))
  nested : ∀ i ∈ H, ∀ j ∈ H, j < i → ∀ n, (j,p n+1) ∈ G (finStep (k i) (p n+1))

/-- One more club refinement synchronises every pair of retained sites.
The row anchor is chosen for the ordered pair, not per height. -/
theorem CommonPeakRows.grid (h : CommonPeakRows k S A d p)
    (hc : SelfRowCap k μ G S d) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) :
    ∃ F : Set (Point δ), IsClub F ∧ PeakGeneratorGrid k μ G (A ∩ F) p := by
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨F,hF,hanchor⟩ := row_anchor_club (μ := μ) (k := k) hd hu hk hc.system
    h.stationary (fun n τ ht ho => hc.plateau.rows n τ ht (ho.mono h.sub))
  refine ⟨F,hF,stationary_inter_isClub hcf h.stationary hF,hc.system,
    fun n => lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_left n d)) (h.lower n),?_,?_,?_⟩
  · intro j hj n
    exact hc.plateau.tail _ (h.sub hj.1) _ ((Nat.le_add_right d n).trans
      ((Nat.le_succ _).trans (h.lower n)))
  · intro n τ ht ho
    exact hc.plateau.rows n τ ht (ho.mono (inter_subset_left.trans h.sub))
  intro i hi j hj hji n
  obtain ⟨U,hU,ha⟩ := hanchor i hi.2 j hj hji
  exact ha.at_value (fun t => (hu.trans (hk t)).le)
    (fun t => (mk_ord_toType δ).trans_lt (hk t)) hc.system hU.ultra
    (h.fixed i hi.1 n U hU)
    ((finStep_lt_omegaStep _ _).trans ((Order.lt_succ _).trans (hc.below _ (h.sub hi.1))))

end InfinitaryCombinatorics.PCF

/-!
# An actual pure reading controls its entire earlier peak row
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
theorem PeakGeneratorGrid.cover (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hu : CutLaw H i U) (n : ℕ)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => p n)) U) (length ν))
    (hj : j ∈ H) (hji : j < i) : (j,p n + 1) ∈ G ν := by
  have he := U.eventually_and (U.eventually_and hu.sites (hu.finalSeg _ hji))
    (pairedRow_generator hk hp h.system hu.ultra ht)
  by_contra hn
  apply hu.ultra.1.not_eventually_of_forall_not _ he
  intro t ht'
  exact hn (h.system.transitive _ (t,p n+1) ht'.2 (h.nested _ ht'.1.1.1 j hj ht'.1.2 n))

theorem PeakGeneratorGrid.maximum (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hu : CutLaw H i U) (n : ℕ)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => p n)) U) (length ν))
    (hs : OnSupport (pairedRow k (fun _ => p n)) (H ∩ Iio i) τ) : τ ≤ ν := by
  obtain ⟨W,hW,hs,hw⟩ := hs
  exact pairedRow_le_of_generator hk hp h.system hW hw (W.eventually_mono
    ((hW.small_or_compl_small _).resolve_left hs) fun _ hj => h.cover hk hp hu n ht hj.1 hj.2)

theorem PeakGeneratorGrid.equal (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    {W : Ideal (Point δ)} (hu : CutLaw H i U) (hw : CutLaw H i W) (n : ℕ)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => p n)) U) (length ν))
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => p n)) W) (length τ)) : ν = τ :=
  le_antisymm (h.maximum hk hp hw n hv
    ⟨U,hu.ultra,fun hn => (hu.ultra.small_iff_not_eventually _).mp hn hu.sites,ht⟩)
    (h.maximum hk hp hu n ht
      ⟨W,hw.ultra,fun hn => (hw.ultra.small_iff_not_eventually _).mp hn hw.sites,hv⟩)

end InfinitaryCombinatorics.PCF

/-!
# Pure row addresses at external accumulation cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
/-- All rows keep the same original support H and the same upper
terminal reading τ. The assigned address x n is a global one and is
not asserted to equal i. -/
structure PeakReadings (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (H : Set (Point δ))
    (p : ℕ → ℕ) (i : Point δ) (τ : Cardinal.{u}) (x : ℕ → Point δ) : Prop where
  grid : PeakGeneratorGrid k μ G H p
  limit : i ∈ StrictLimitPoints H
  below : τ < μ
  terminal : ∀ U, CutLaw H i U →
    HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)
  row : ∀ n, ∀ U, CutLaw H i U →
    HasTrueCofinality (frame (pairedRow k (fun _ => p n)) U)
      (length (finStep (k (x n)) (p n+1)))

theorem PeakGeneratorGrid.read (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hi : i ∈ StrictLimitPoints H) (hb : τ < μ)
    (ht : ∀ U, CutLaw H i U → HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    ∃ x, PeakReadings k μ G H p i τ x := by
  obtain ⟨U,hU⟩ := prefix_cut_exists hi
  have hx (n) : ∃ t, HasTrueCofinality (frame (pairedRow k (fun _ => p n)) U)
      (length (finStep (k t) (p n+1))) := by
    obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => p n))
      (fun j => finStep_regular (hk j) _) hU.ultra
    have he := terminal_generator_large hk hp h.system hU.ultra (ht _ hU)
    have hle : ν ≤ τ := pairedRow_le_of_generator hk hp h.system hU.ultra hv
      (U.eventually_mono (U.eventually_and hU.sites he) fun t h' =>
        h.system.transitive _ (t,0) h'.2 (h.tail _ h'.1.1 n))
    obtain ⟨t,heq⟩ := h.rows _ ν (hle.trans_lt hb)
      ⟨U,hU.ultra,fun hh => (hU.ultra.small_iff_not_eventually _).mp hh
        (U.eventually_mono hU.sites fun _ hj => hj.1),hv⟩
    subst ν
    exact ⟨t,hv⟩
  choose x hx' using hx
  refine ⟨x,h,hi,hb,ht,?_⟩
  intro n W hW
  obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => p n))
    (fun j => finStep_regular (hk j) _) hW.ultra
  exact h.equal hk hp hW hU n hv (hx' n) ▸ hv

theorem PeakReadings.bounded (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (n) (ha : A ⊆ H) (hl : i ∈ StrictLimitPoints A) :
    HasTrueCofinality (frame (pairedRow k (fun _ => p n)) (cutWindow (A ∩ Iio i) i hl.1))
      (length (finStep (k (x n)) (p n+1))) := by
  obtain ⟨U,hU⟩ := prefix_cut_exists hl
  apply tcf_of_all_extensions (fun j => finStep_regular (hk j) (p n))
    (fun j => (hp j).trans (lt_finStep_succ _ _)) (cutWindow.positive hU hU.sites)
  intro W hW hw
  exact h.row n W ((cutWindow.law hW hw Subset.rfl).1.enlarge ha)

end InfinitaryCombinatorics.PCF

/-!
# Generator tests on the genuine mixed addresses
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
/-- The selected positions in the original matrix. -/
def peakSites (p : ℕ → ℕ) (x : ℕ → Point δ) (n : ULift.{u} ℕ) : Point δ × ℕ :=
  (x n.down,p n.down + 1)

noncomputable section

/-- Their numerical values are the actual cofinalities of the pure rows. -/
def peakValues (k : Point δ → Cardinal.{u}) (p : ℕ → ℕ) (x : ℕ → Point δ) :=
  rowArray k ∘ peakSites p x

end

theorem PeakReadings.upper (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (n : ULift.{u} ℕ) : peakSites p x n ∈ G τ := by
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  have he := terminal_generator_large hk hp h.grid.system hU.ultra (h.terminal _ hU)
  have hv := hU.ultra.pushforward (fun j => (j,p n.down+1))
  have ha : U.Eventually fun j => (j,p n.down+1) ∈ G τ :=
    U.eventually_mono (U.eventually_and hU.sites he) fun j hj =>
      h.grid.system.transitive _ (j,0) hj.2 (h.grid.tail j hj.1.1 n.down)
  apply ((h.grid.system.closed _).subset : pcfClosure (rowArray k) (G τ) ⊆ _)
  exact ⟨_,hv,fun hn => (hv.small_iff_not_eventually _).mp hn ha,
    (raw_height_iff hk hp hU.ultra (fun _ => p n.down) _).mpr (h.row _ _ hU)⟩

/-- A single generator containing a cofinal set of the mixed addresses
already covers every original terminal position below this cut. -/
theorem PeakReadings.lower (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hf : FreeHeights L) (he : L.Eventually fun n => peakSites p x n ∈ G ν)
    (hj : j ∈ H) (hlt : j < i) : (j,0) ∈ G ν := by
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  by_contra hn
  obtain ⟨a,ha⟩ := missing_pure_tail hk hw h.grid.system hn
  apply hf.ultra.1.not_eventually_of_forall_not _ (L.eventually_and (hf.tail a) he)
  intro n hn'
  have hr := h.grid.cover hk hp hU _ (h.row n.down _ hU) hj hlt
  exact ha _ (hn'.1.trans (h.grid.grows n.down).le)
    (h.grid.system.transitive _ (peakSites p x n) hn'.2 hr)

end InfinitaryCombinatorics.PCF

/-!
# A second true height limit on the original finite addresses
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
theorem peakSite_small (hk : ∀ j, ℵ₀ ≤ k j) (y : Point δ × ℕ) :
    #(ULift.{u} ℕ) < rowArray k y := by
  simp only [mk_uLift,mk_nat,lift_aleph0]
  rcases y with ⟨j,_|n⟩
  · exact (hk j).trans_lt ((lt_omegaStep _).trans (Order.lt_succ _))
  exact (hk j).trans_lt (lt_finStep_succ _ n)

/-- All free laws on the heights give the same terminal value as
the original row. This does not exchange two arbitrary ultrafilters. -/
theorem PeakReadings.height (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hf : FreeHeights L) :
    HasTrueCofinality (frame (peakValues k p x) L) (length τ) := by
  obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := peakValues k p x)
    (fun n => rowArray_regular hk (peakSites p x n)) hf.ultra
  have ht := (readout_tcf_iff (peakSites p x) (rowArray_regular hk)
    (peakSite_small hk) hf.ultra ν).mpr hv
  have hz := hf.ultra.pushforward (peakSites p x)
  have hle : ν ≤ τ := h.grid.system.tcf_le_of_mem hz ht
    ((Ideal.pushforward_eventually_iff _ _ _).mpr (L.eventually_mono (hf.tail 0)
      fun n _ => h.upper hk hp n))
  have he := ultra_generator (rowArray_regular hk) (rowArray_progressive hk hp)
    (h.grid.system.generates _) hz ht
  have hc := (hz.small_or_compl_small _).resolve_left he
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  have hge : τ ≤ ν := terminal_le_of_mem hk hp h.grid.system hU.ultra (h.terminal U hU)
    (U.eventually_mono hU.sites fun _ hj => h.lower hk hp hw hf hc hj.1 hj.2)
  exact le_antisymm hle hge ▸ hv

/-- The conclusion is a genuine scale modulo the bounded height
ideal, on any preselected cofinal set of heights. -/
theorem PeakReadings.frechet (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hz : IsCofinal Z) :
    HasTrueCofinality (frame (peakValues k p x) (heightFr Z)) (length τ) := by
  apply tcf_of_all_extensions (fun n => rowArray_regular hk (peakSites p x n))
    (fun n => peakSite_small hk (peakSites p x n)) (heightFr_proper hz)
  exact fun _ hL he => h.height hk hp hw (freeHeights_of_extends hL he)

end InfinitaryCombinatorics.PCF

/-!
# Actual receiver heights avoid every smaller generator
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
theorem PeakReadings.le (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (n : ℕ) : finStep (k (x n)) (p n+1) ≤ τ := by
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  have he := terminal_generator_large hk hp h.grid.system hU.ultra (h.terminal _ hU)
  exact pairedRow_le_of_generator hk hp h.grid.system hU.ultra (h.row n U hU)
    (U.eventually_mono (U.eventually_and hU.sites he) fun j hj =>
      h.grid.system.transitive _ (j,0) hj.2 (h.grid.tail _ hj.1.1 n))

theorem PeakReadings.avoid (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hv : ν < τ) : ∃ a, ∀ n ≥ a, (x n,p n+1) ∉ G ν := by
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  have he : ∃ j ∈ H, j < i ∧ (j,0) ∉ G ν := by
    by_contra hn
    apply hv.not_ge
    exact terminal_le_of_mem hk hp h.grid.system hU.ultra (h.terminal _ hU)
      (U.eventually_mono hU.sites fun l hl => Classical.byContradiction
        (fun hm => hn ⟨l,hl.1,hl.2,hm⟩))
  obtain ⟨j,hj,hji,ho⟩ := he
  obtain ⟨a,ha⟩ := missing_pure_tail hk hw h.grid.system ho
  refine ⟨a,fun n hn hm => ?_⟩
  exact ha _ (hn.trans (h.grid.grows n).le) (h.grid.system.transitive _ (x n,p n+1)
    hm (h.grid.cover hk hp hU n (h.row n _ hU) hj hji))

/-- No fixed minimal-pp block can recur cofinally in the sequence
of actual peak addresses of a missing terminal value. -/
theorem PeakReadings.escape (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hn : τ ∉ range (horizontalRow k 0)) (j : Point δ) :
    ∃ a, ∀ n ≥ a, omegaStep (k (x n)) ≠ omegaStep (k j) := by
  have hs := omegaStep_singular (hk j)
  have he : Order.succ (omegaStep (k j)) ≠ τ := fun he => hn ⟨j,he⟩
  rcases lt_or_gt_of_ne he with hlo|hhi
  · obtain ⟨ξ,hξ,ht⟩ := (h.grid.system.generates _).tail_of_minimal_pp
      hs (rowArray_regular hk) (rowArray_progressive hk hp) (hw j)
    obtain ⟨m,hm⟩ := uniform_finStep_cross ξ
    obtain ⟨d,hd⟩ := h.avoid hk hp hw hlo
    refine ⟨max m d,fun n hnm heq => ?_⟩
    exact hd n (le_of_max_le_right hnm) (ht (x n,p n+1)
      (hm _ ((le_of_max_le_left hnm).trans (h.grid.grows n).le) _
        (hξ.trans_eq heq.symm)) ((finStep_lt_omegaStep _ _).trans_eq heq))
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  obtain ⟨ν,hν,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) hU.ultra
  have hr : τ.IsRegular := unique_tcf _ ht (h.terminal _ hU) ▸ hν
  have hlt : τ < omegaStep (k j) := lt_of_le_of_ne (Order.lt_succ_iff.mp hhi)
    (fun h' => hs.not_isRegular (h' ▸ hr))
  obtain ⟨m,hm⟩ := uniform_finStep_cross τ
  exact ⟨m,fun n hnm heq => (h.le hk hp n).not_gt
    (hm _ (hnm.trans (h.grid.grows n).le) _ (hlt.trans_eq heq.symm))⟩

end InfinitaryCombinatorics.PCF

/-!
# Peak receivers stay within a single gap and escape each fixed block
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
theorem PeakReadings.address_window (h : PeakReadings k μ G H p i τ x)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k) (n : ℕ) : i ≤ x n ∧ ∀ j, τ < k j → x n < j := by
  have h0 (j) := (hu.trans (hk j)).le
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) h.limit)
  have hs := hc.singular hg hi hu (hk i)
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  have hl := hU.lower hc hg hi hs (fun t => finStep_regular (h0 t) (p n))
    (fun _ => lt_finStep_succ _ _) (h.row n U hU)
  refine ⟨le_of_not_gt fun hn => hl.not_ge (finStep_lt (hg hn) hs _).le,?_⟩
  intro j hj
  exact hg.lt_iff_lt.mp (((lt_finStep_succ _ _).trans_le
    (h.le h0 (fun t => (mk_ord_toType δ).trans_lt (hk t)) n)).trans hj)

theorem PeakReadings.eventually_beyond (h : PeakReadings k μ G H p i τ x)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hn : τ ∉ range (horizontalRow k 0)) :
    ∃ a, ∀ n ≥ a, omegaStep (k i) ≤ k (x n) := by
  obtain ⟨a,ha⟩ := h.escape (fun t => (hu.trans (hk t)).le)
    (fun t => (mk_ord_toType δ).trans_lt (hk t)) hw hn i
  refine ⟨a,fun n hna => le_of_not_gt fun hlt => ?_⟩
  exact ha n hna (le_antisymm (omegaStep_le hlt (omegaStep_singular (hu.trans (hk i)).le))
    (omegaStep_monotone (hg.monotone (h.address_window hu hk hg hc n).1)))

end InfinitaryCombinatorics.PCF

/-!
# A single stationary grid with commuting bounded-ideal products at external cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
/-- Under the self-address alternative, thin once for all peaks. At
each external limit there is one tuple of genuine receiver addresses.
Both products are on the original rows: horizontal limits use every
cofinal thinning, and the height limit uses any cofinal set of heights.
No arbitrary interchange of two ultrafilters is postulated. -/
theorem RecurrentPrefixTower.peak_rectangle (h : RecurrentPrefixTower k μ G E Q T V b)
    {f r : ℕ → ℕ} (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hR : ReceiverData k μ C D G P r f) (hq : Q ⊆ E) (he : E ⊆ D)
    (hA : PcfProject.Stationary A) (ha : TowerAddresses k b T A id) :
    ∃ H ⊆ A, ∃ p, PeakGeneratorGrid k μ G H p ∧
      PcfProject.Stationary {i ∈ StrictLimitPoints H | b i ∉ range (horizontalRow k 0)} ∧
      ∀ i ∈ StrictLimitPoints H, ∃ x, PeakReadings k μ G H p i (b i) x ∧
        (∀ n, ∀ X ⊆ H, ∀ hi : i ∈ StrictLimitPoints X,
          HasTrueCofinality (frame (pairedRow k (fun _ => p n)) (cutWindow (X ∩ Iio i) i hi.1))
            (length (finStep (k (x n)) (p n+1)))) ∧
        (∀ Z, IsCofinal Z → HasTrueCofinality (frame (peakValues k p x) (heightFr Z))
          (length (b i))) ∧
        (b i ∉ range (horizontalRow k 0) →
          (∀ j, ∃ a, ∀ n ≥ a, omegaStep (k (x n)) ≠ omegaStep (k j)) ∧
          ∃ a, ∀ n ≥ a, omegaStep (k i) ≤ k (x n) ∧ ∀ j ∈ T, i < j → x n < j) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨S,hS,d,hs⟩ := h.self_cap hd hu hR hq he hA ha
  obtain ⟨p,L,_,hl⟩ := hs.common_peaks hd hu h0 hp hg hc
  obtain ⟨F,_,hF⟩ := hl.grid hs hd hu hk
  let H := S ∩ L ∩ F
  have hHA : H ⊆ A := inter_subset_left.trans (hl.sub.trans hS)
  refine ⟨H,hHA,p,hF,?_,?_⟩
  · refine stationary_mono ?_ (stationary_inter_isClub hcf h.missed
      (strictLimitPoints_isClub hcf (stationary_isCofinal hF.stationary)))
    exact fun _ hj => ⟨hj.2,hj.1.2⟩
  intro i hi
  have hi' := strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed
    (strictLimitPoints_mono (hHA.trans ha.sub) hi)
  have hall (U) (hU : CutLaw H i U) :
      HasTrueCofinality (frame (horizontalRow k 0) U) (length (b i)) :=
    ha.terminal h h0 hp hR.system hq (hU.enlarge (by simpa only [Set.image_id] using hHA))
  obtain ⟨x,hx⟩ := hF.read h0 hp hi (h.table.active _ (h.active hi')).below hall
  refine ⟨x,hx,fun n _ hX hl' => hx.bounded h0 hp n hX hl',
    fun _ hz => hx.frechet h0 hp hw hz,?_⟩
  intro hn
  obtain ⟨a,ha'⟩ := hx.eventually_beyond hu hk hg hc hw hn
  exact ⟨hx.escape h0 hp hw hn,a,fun n hn' => ⟨ha' n hn',fun j hj hlt =>
    (hx.address_window hu hk hg hc n).2 j (h.interleaved _ hi' _ hj hlt)⟩⟩

end InfinitaryCombinatorics.PCF
