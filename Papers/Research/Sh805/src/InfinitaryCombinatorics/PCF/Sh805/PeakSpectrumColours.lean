import InfinitaryCombinatorics.PCF.Sh805.FixedRowRectangle

/-!
# A higher ambient pure row cannot be covered at a lower level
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
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
/-- The test is on the whole original admissible set C, not just
on the stationary grid. A true label below μ has an address, and
continuity puts that address at or above the cut. -/
theorem higher_row_not_covered (hm : μ.IsSingular)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hG : JechSystem (rowArray k) G) (hij : n < m)
    (hr : ∀ ν < μ, OnSupport (pairedRow k (fun _ => m)) C ν →
      ν ∈ range (pairedRow k (fun _ => m)))
    (hX : X ⊆ C) (hi : i ∈ StrictLimitPoints X)
    (he : ∀ j ∈ X, j < i → (j,m+1) ∈ G (finStep (k i) (n+1))) : False := by
  have h0 (j) := (hu.trans (hk j)).le
  have hs (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hi' := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hi)
  have hsi := hc.singular hg hi' hu (hk i)
  obtain ⟨U,hU⟩ := prefix_cut_exists hi
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => m))
    (fun j => finStep_regular (h0 j) m) hU.ultra
  have hv : ν ≤ finStep (k i) (n+1) := pairedRow_le_of_generator h0 hs hG hU.ultra ht
    (U.eventually_mono hU.sites fun j hj => he j hj.1 hj.2)
  obtain ⟨t,heq⟩ := hr ν (hv.trans_lt (finStep_lt (hb i) hm _))
    ⟨U,hU.ultra,fun hn => (hU.ultra.small_iff_not_eventually _).mp hn
      (U.eventually_mono hU.sites fun _ hj => hX hj.1),ht⟩
  have hl := hU.lower hc hg hi' hsi (fun j => finStep_regular (h0 j) m)
    (fun _ => lt_finStep_succ _ _) ht
  have hit : i ≤ t := le_of_not_gt fun hti =>
    hl.not_ge (heq.ge.trans (finStep_lt (hg hti) hsi _).le)
  exact ((finStep_strictMono (k i)) (Nat.succ_lt_succ hij)).not_ge
    (((finStep_strictMono_base _).monotone (hg.monotone hit)).trans (heq.le.trans hv))

end InfinitaryCombinatorics.PCF

/-!
# A single-height crossing against any grid upper station is bounded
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
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
/-- The upper station can vary with the tested point. Closing once
under a choice of upper stations pushes all crossings back to the
same lower generator at a stationary grid point. -/
theorem PeakGeneratorGrid.no_cofinal_cross (h : PeakGeneratorGrid k μ G H p)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hr : ∀ ν < μ, OnSupport (pairedRow k (fun _ => m)) C ν →
      ν ∈ range (pairedRow k (fun _ => m)))
    (hn : p n < m) :
    ¬ IsCofinal {j ∈ C | ∃ l ∈ H, (j,m+1) ∈ G (finStep (k l) (p n+1))} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  let X := {j ∈ C | ∃ l ∈ H, (j,m+1) ∈ G (finStep (k l) (p n+1))}
  intro hx
  choose! a ha he using fun j (hj : j ∈ X) => hj.2
  obtain ⟨F,hF,hf⟩ := club_closed_below hd hu a
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  have hs := stationary_inter_isClub hcf h.stationary
    (hF.inter hcf (strictLimitPoints_isClub hcf hx))
  obtain ⟨i,hi,_⟩ := stationary_isCofinal hs (Classical.choice (point_nonempty hd))
  apply higher_row_not_covered (X := X) hm hu hk hb hg hc h.system hn hr
    (fun _ hj => hj.1) hi.2.2
  intro j hj hji
  exact h.system.transitive _ (a j,p n+1)
    (h.nested _ hi.1 _ (ha j hj) (hf i hi.2.1 j hji) n) (he j hj)

end InfinitaryCombinatorics.PCF

/-!
# One tail for all finite cross-height exclusions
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
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
/-- High inputs are from the full ambient C. Only the upper caps
are required to be the nested pure ones. No order assumption on
the two station indices is made. -/
def PeakSeparation (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (C H : Set (Point δ)) (p : ℕ → ℕ) (t : Point δ) : Prop :=
  ∀ j ∈ C, t < j → ∀ l ∈ H, ∀ n m, p n < m →
    (j,m+1) ∉ G (finStep (k l) (p n+1))

theorem PeakGeneratorGrid.separate (h : PeakGeneratorGrid k μ G H p)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hr : ∀ m, ∀ ν < μ, OnSupport (pairedRow k (fun _ => m)) C ν →
      ν ∈ range (pairedRow k (fun _ => m))) :
    ∃ t, PeakSeparation k G C H p t := by
  classical
  letI := point_nonempty hd
  have hω : #(ULift.{u} ℕ) < δ := by simpa only [mk_uLift,mk_nat,lift_aleph0] using hu
  choose! a ha using fun n m (hn : p n < m) =>
    not_isCofinal_iff.mp (h.no_cofinal_cross hm hd hu hk hb hg hc (hr m) hn)
  choose s hs using fun n => strict_bound hd hω (fun m => a n m.down)
  obtain ⟨t,ht⟩ := strict_bound hd hω (fun n => s n.down)
  refine ⟨t,fun j hj htj l hl n m hn he => ?_⟩
  have hl' : j < a n m := ha n m hn j ⟨hj,l,hl,he⟩
  exact htj.not_ge ((hl'.trans (hs n ⟨m⟩)).trans (ht ⟨n⟩)).le

end InfinitaryCombinatorics.PCF

/-!
# Capture every low spectral label of a pure peak inside one cap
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
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
/-- A bounded spectral value of an original peak row is not merely
numerically below some later cap. Its entire generator is contained
in that cap, using the original range hypothesis and closure. -/
theorem PeakGeneratorGrid.low_contained (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hv : ν < μ)
    (ho : OnSupport (pairedRow k (fun _ => p n)) H ν) :
    ∃ l ∈ H, G ν ⊆ G (finStep (k l) (p n+1)) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨s,heq⟩ := h.rows _ _ hv ho
  subst ν
  obtain ⟨t,hst⟩ := exists_gt s
  obtain ⟨l,hl,htl⟩ := stationary_isCofinal h.stationary t
  obtain ⟨U,hu,hn,ht⟩ := ho
  have he := U.eventually_and ((hu.small_or_compl_small _).resolve_left hn)
    (pairedRow_generator hk hp h.system hu ht)
  have ha : U.Eventually fun j => (j,p n+1) ∈ G (finStep (k l) (p n+1)) := by
    refine U.eventually_mono he fun j hj => h.nested l hl j hj.1 ?_ n
    have hj' : finStep (k j) (p n+1) ≤ finStep (k s) (p n+1) :=
      (h.system.generates _).le (rowArray_regular hk) hj.2
    exact (hg.le_iff_le.mp ((finStep_strictMono_base _).le_iff_le.mp hj')).trans_lt
      (hst.trans_le htl)
  refine ⟨l,hl,h.system.transitive _ (s,p n+1) ?_⟩
  have hz := hu.pushforward (fun j => (j,p n+1))
  apply ((h.system.closed _).subset : pcfClosure (rowArray k)
    (G (finStep (k l) (p n+1))) ⊆ _)
  exact ⟨_,hz,fun hx => (hz.small_iff_not_eventually _).mp hx ha,
    (raw_height_iff hk hp hu (fun _ => p n) _).mpr ht⟩

end InfinitaryCombinatorics.PCF

/-!
# Exclude entire higher-row spectra, not just coordinates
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
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
/-- The upper test can mix arbitrarily many source stations and any
number of heights strictly above p(n). It need not be a graph. -/
def pureAbove (C : Set (Point δ)) (t : Point δ) (d : ℕ) : Set (Point δ × ℕ) :=
  {q | q.1 ∈ C ∧ t < q.1 ∧ d + 1 < q.2}

theorem PeakSeparation.above (hs : PeakSeparation k G C H p t)
    (hl : l ∈ H) (hy : y ∈ pureAbove C t (p n)) :
    y ∉ G (finStep (k l) (p n+1)) := by
  rcases y with ⟨j,_|m⟩
  · exact False.elim ((Nat.not_lt_zero _) hy.2.2)
  exact hs j hy.1 hy.2.1 l hl n m (Nat.lt_of_succ_lt_succ hy.2.2)

theorem PeakSeparation.disjoint_spectrum (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hv : ν < μ)
    (ho : OnSupport (pairedRow k (fun _ => p n)) H ν) :
    ¬ OnSupport (rowArray k) (pureAbove C t (p n)) ν := by
  obtain ⟨l,hl,he⟩ := h.low_contained hd hk hp hg hv ho
  rintro ⟨W,hw,hn,ht⟩
  apply ultra_generator (rowArray_regular hk) (rowArray_progressive hk hp)
    (h.system.generates _) hw ht
  exact W.subset_small ((hw.small_or_compl_small _).resolve_left hn)
    (fun _ hy hy' => hs.above hl hy' (he hy))

end InfinitaryCombinatorics.PCF

/-!
# No ambient terminal label or even mixed high input can realize the same low value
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
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
/-- Terminal membership at a late point would force all of its
sufficiently high finite entries back into this same cap. -/
theorem PeakSeparation.not_terminal (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hl : l ∈ H) (hj : j ∈ C) (ht : t < j) (n : ℕ) :
    (j,0) ∉ G (finStep (k l) (p n+1)) := by
  intro hmem
  obtain ⟨d,hd⟩ := omegaStep_tail (r := fun m => (j,m+1)) (hk j)
    (rowArray_regular hk) (rowArray_progressive hk hp) (hw j) (fun _ => rfl)
      (h.system.generates _)
  exact hs j hj ht l hl n (max d (p n+1)) ((Nat.lt_succ_self _).trans_le (le_max_right _ _))
    (h.system.transitive _ (j,0) hmem (hd _ (le_max_left _ _)))

theorem PeakSeparation.disjoint_terminal (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hg : StrictMono k) (hv : ν < μ)
    (ho : OnSupport (pairedRow k (fun _ => p n)) H ν) :
    ¬ OnSupport (horizontalRow k 0) (C ∩ Ioi t) ν := by
  obtain ⟨l,hl,he⟩ := h.low_contained hd hk hp hg hv ho
  rintro ⟨U,hu,hn,ht⟩
  have ha := U.eventually_and ((hu.small_or_compl_small _).resolve_left hn)
    (terminal_generator_large hk hp h.system hu ht)
  exact hu.1.not_eventually_of_forall_not
    (fun _ hj => hs.not_terminal h hk hp hw hl hj.1.1 hj.1.2 n (he hj.2)) ha

/-- The low spectrum of a peak excludes even a mixture of late
terminal *and* arbitrary higher finite inputs at once. -/
theorem PeakSeparation.mixed (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hg : StrictMono k) (hv : ν < μ)
    (ho : OnSupport (pairedRow k (fun _ => p n)) H ν) :
    ¬ OnSupport (rowArray k) {q | q.1 ∈ C ∧ t < q.1 ∧ (q.2 = 0 ∨ p n+1 < q.2)} ν := by
  obtain ⟨l,hl,he⟩ := h.low_contained hd hk hp hg hv ho
  rintro ⟨W,hw',hn,ht⟩
  apply ultra_generator (rowArray_regular hk) (rowArray_progressive hk hp)
    (h.system.generates _) hw' ht
  refine W.subset_small ((hw'.small_or_compl_small _).resolve_left hn) ?_
  rintro ⟨j,m⟩ hy ⟨hj,hjt,hm⟩
  rcases hm with hm|hm
  · change m = 0 at hm
    subst m
    exact hs.not_terminal h hk hp hw hl hj hjt n (he hy)
  exact hs.above (n := n) (y := (j,m)) hl ⟨hj,hjt,hm⟩ (he hy)

end InfinitaryCombinatorics.PCF

/-!
# Peak colours separate even when the two external cuts differ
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
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
theorem PeakReadings.onsupport (h : PeakReadings k μ G H p i τ x) (n : ℕ) :
    OnSupport (pairedRow k (fun _ => p n)) H (finStep (k (x n)) (p n+1)) := by
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  exact ⟨U,hU.ultra,fun hn => (hU.ultra.small_iff_not_eventually _).mp hn
    (U.eventually_mono hU.sites fun _ hj => hj.1),h.row n U hU⟩

/-- Distinct numerical levels give distinct labels globally, including
at different external reading cuts. The sequence p itself need not be
injective. The larger level has to be read beyond the one common bound. -/
theorem PeakSeparation.distinct_readings (hs : PeakSeparation k G C H p t)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hHC : H ⊆ C)
    (h : PeakReadings k μ G H p i τ x)
    (h' : PeakReadings k μ G H p j ν a)
    (hj : t < j) (hm : p n < p m) :
    finStep (k (x n)) (p n+1) ≠ finStep (k (a m)) (p m+1) := by
  obtain ⟨l,hl,he⟩ := h.grid.low_contained hd hk hp hg
    ((h.le hk hp n).trans_lt h.below) (h.onsupport n)
  obtain ⟨s,hS,hts,hsj⟩ := h'.limit.2 t hj
  obtain ⟨U,hU⟩ := prefix_cut_exists h'.limit
  intro hEq
  rw [hEq] at he
  exact hs s (hHC hS) hts l hl n _ hm (he (h'.grid.cover hk hp hU m (h'.row m U hU) hS hsj))

end InfinitaryCombinatorics.PCF
