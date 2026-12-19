import InfinitaryCombinatorics.PCF.Sh805.FixedRowRectangle

/-!
# Order intervals for actual coordinates between the pure-row generators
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
/-- Both comparisons refer to the original smooth generators.
No inequality of bare regular cardinals is used as a substitute. -/
structure PeakBetween (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (H : Set (Point δ)) (p : ℕ → ℕ)
    (j : Point δ) (n : ℕ) (y : Point δ × ℕ) : Prop where
  lower : ∀ t ∈ H, t < j → (t,p n+1) ∈ G (rowArray k y)
  upper : ∀ t ∈ H, j < t → y ∈ G (finStep (k t) (p n+1))

theorem PeakGeneratorGrid.raw_between (h : PeakGeneratorGrid k μ G H p)
    (hj : j ∈ H) (n : ℕ) : PeakBetween k G H p j n (j,p n+1) :=
  ⟨fun t ht htj => h.nested j hj t ht htj n,
   fun t ht hjt => h.nested t ht j hj hjt n⟩

/-- There are no unfillable gaps. A ceiling gives one admissible
choice even at a point which is neither retained nor a limit. -/
theorem PeakGeneratorGrid.between_exists (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (j : Point δ) (n : ℕ) : ∃ y, PeakBetween k G H p j n y := by
  have hn : (H ∩ Ici j).Nonempty := stationary_isCofinal h.stationary j
  let s := wellFounded_lt.min (H ∩ Ici j) hn
  have hs : s ∈ H ∩ Ici j := wellFounded_lt.min_mem _ _
  refine ⟨(s,p n+1),fun t ht htj => h.nested _ hs.1 t ht (htj.trans_le hs.2) n,?_⟩
  intro t ht hjt
  have hst : s ≤ t := wellFounded_lt.min_le (show t ∈ H ∩ Ici j from ⟨ht,hjt.le⟩)
  rcases hst.eq_or_lt with he|hl
  · subst t
    exact (h.system.generates _).fiber (rowArray_regular hk) (rowArray_progressive hk hp) rfl
  exact h.nested t ht s hs.1 hl n

end InfinitaryCombinatorics.PCF

/-!
# Interpolate a whole column by genuine receiver addresses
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
/-- An external address is itself in the same generator interval,
even when it lies strictly to the right of the index it reads. -/
theorem PeakReadings.between (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (n : ℕ) : PeakBetween k G H p i n (x n,p n+1) := by
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  refine ⟨fun _ ht hti => h.grid.cover hk hp hU n (h.row _ _ hU) ht hti,?_⟩
  intro t ht hit
  have hv := hU.ultra.pushforward (fun j => (j,p n+1))
  have ha : U.Eventually fun j => (j,p n+1) ∈ G (finStep (k t) (p n+1)) :=
    U.eventually_mono hU.sites (fun j hj =>
      h.grid.nested t ht j hj.1 (lt_trans hj.2 hit) n)
  apply ((h.grid.system.closed _).subset : pcfClosure (rowArray k)
    (G (finStep (k t) (p n+1))) ⊆ _)
  exact ⟨_,hv,fun hn => (hv.small_iff_not_eventually _).mp hn ha,
    (raw_height_iff hk hp hU.ultra (fun _ => p n) _).mpr (h.row n _ hU)⟩

def PeakMesh (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (H : Set (Point δ)) (p : ℕ → ℕ) (z : Point δ → ℕ → Point δ × ℕ) : Prop :=
  ∀ j n, PeakBetween k G H p j n (z j n)

/-- A mesh can retain each original station and independently insert
the actual chosen receiver sequence on every external limit. -/
theorem PeakGeneratorGrid.fill (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (a : Point δ → ℕ → Point δ)
    (ha : ∀ j ∈ StrictLimitPoints H, j ∉ H → ∃ ν, PeakReadings k μ G H p j ν (a j)) :
    ∃ z, PeakMesh k G H p z ∧
      (∀ j ∈ H, ∀ n, z j n = (j,p n+1)) ∧
      (∀ j ∈ StrictLimitPoints H, j ∉ H → ∀ n, z j n = (a j n,p n+1)) := by
  classical
  choose y hy using h.between_exists hk hp
  let z := fun j n => if j ∈ H then (j,p n+1) else
    if j ∈ StrictLimitPoints H then (a j n,p n+1) else y j n
  refine ⟨z,?_,fun j hj n => by simp only [z,if_pos hj],
    fun j hj hj' n => by simp only [z,if_neg hj',if_pos hj]⟩
  intro j n
  by_cases hj : j ∈ H
  · simpa only [z,if_pos hj] using h.raw_between hj n
  by_cases ht : j ∈ StrictLimitPoints H
  · obtain ⟨_,he⟩ := ha j ht hj
    simpa only [z,if_neg hj,if_pos ht] using he.between hk hp n
  simpa only [z,if_neg hj,if_neg ht] using hy j n

end InfinitaryCombinatorics.PCF

/-!
# One actual upper coordinate and one original lower station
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
theorem PeakReadings.cap (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hy : PeakBetween k G H p j n y) (hj : j < i) :
    y ∈ G (finStep (k (x n)) (p n+1)) := by
  obtain ⟨t,ht,hjt,hti⟩ := h.limit.2 j hj
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  exact h.grid.system.transitive _ (t,p n+1)
    (h.grid.cover hk hp hU n (h.row n U hU) ht hti) (hy.upper t ht hjt)

theorem PeakReadings.terminal_cap (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hy : PeakBetween k G H p j n y) (hj : j < i) :
    y ∈ G τ :=
  h.grid.system.transitive _ (x n,p n+1) (h.upper hk hp ⟨n⟩) (h.cap hk hp hy hj)

/-- The left station depends only on the tested low generator
and the fixed horizontal row, not on any interpolation. -/
theorem PeakReadings.exclude_fixed (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hv : ν < finStep (k (x n)) (p n+1)) :
    ∃ t ∈ H, t < i ∧ ∀ j, t < j → ∀ y, PeakBetween k G H p j n y → y ∉ G ν := by
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  have he : ∃ t ∈ H, t < i ∧ (t,p n+1) ∉ G ν := by
    by_contra hn
    apply hv.not_ge
    exact pairedRow_le_of_generator hk hp h.grid.system hU.ultra (h.row n U hU)
      (U.eventually_mono hU.sites fun t ht => Classical.byContradiction
        (fun hm => hn ⟨t,ht.1,ht.2,hm⟩))
  obtain ⟨t,ht,hti,ho⟩ := he
  exact ⟨t,ht,hti,fun _ htj y hy hm =>
    ho (h.grid.system.transitive _ y hm (hy.lower t ht htj))⟩

end InfinitaryCombinatorics.PCF

/-!
# Uniformly avoid one lower generator throughout a whole moving rectangle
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
/-- One left bound and one natural height work for every later
position, every later height and every admissible value simultaneously.
Neither bound depends on a graph, a mesh or an ultrafilter. -/
theorem PeakReadings.exclude_rectangle (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hv : ν < τ) :
    ∃ t ∈ H, t < i ∧ ∃ a : ℕ, ∀ j, t < j → ∀ n ≥ a, ∀ y,
      PeakBetween k G H p j n y → y ∉ G ν := by
  obtain ⟨U,hU⟩ := prefix_cut_exists h.limit
  have he : ∃ t ∈ H, t < i ∧ (t,0) ∉ G ν := by
    by_contra hn
    apply hv.not_ge
    exact terminal_le_of_mem hk hp h.grid.system hU.ultra (h.terminal _ hU)
      (U.eventually_mono hU.sites fun t ht => Classical.byContradiction
        (fun hm => hn ⟨t,ht.1,ht.2,hm⟩))
  obtain ⟨t,ht,hti,ho⟩ := he
  obtain ⟨a,ha⟩ := missing_pure_tail hk hw h.grid.system ho
  refine ⟨t,ht,hti,a,fun _ htj n hn y hy hm => ?_⟩
  exact ha _ (hn.trans (h.grid.grows n).le)
    (h.grid.system.transitive _ y hm (hy.lower t ht htj))

end InfinitaryCombinatorics.PCF

/-!
# Genuine joint cofinality on arbitrary dependent traversals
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
/-- Any joint law tending left-to-right to the cut and up the height
axis is enough. The selection need not factor through the pair of
projections. In particular the law need not be any iterated product. -/
theorem PeakReadings.traversal (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    {I : Type u} {K : Ideal I} (hK : K.IsProper)
    (hs : ∀ y, #I < rowArray k y)
    (s : I → Point δ) (d : I → ℕ) (w : I → Point δ × ℕ)
    (he : K.Eventually fun l => s l < i ∧ PeakBetween k G H p (s l) (d l) (w l))
    (hf : ∀ t, t < i → K.Eventually fun l => t < s l)
    (hg : ∀ a, K.Eventually fun l => a ≤ d l) :
    HasTrueCofinality (frame (rowArray k ∘ w) K) (length τ) := by
  apply h.grid.system.sandwich_readout (rowArray_regular hk)
    (rowArray_progressive hk hp) hs hK w
  · exact K.eventually_mono he (fun _ hl => h.terminal_cap hk hp hl.2 hl.1)
  intro ν hv
  obtain ⟨t,_,hti,a,ha⟩ := h.exclude_rectangle hk hp hw hv
  exact K.eventually_mono (K.eventually_and he (K.eventually_and (hf t hti) (hg a)))
    (fun l hl => ha _ hl.2.1 _ hl.2.2 _ hl.1.2)

end InfinitaryCombinatorics.PCF

/-!
# Horizontal and divergent graph readouts, including all gaps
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
/-- On a fixed row, the exact horizontal value persists across every
admissible interpolation and every cofinal thinning of the ambient cut.
Here X is not required to lie in H. -/
theorem PeakReadings.mesh_column (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hz : PeakMesh k G H p z) (hX : i ∈ StrictLimitPoints X) (n : ℕ) :
    HasTrueCofinality (frame (fun j => rowArray k (z j n))
      (cutWindow (X ∩ Iio i) i hX.1)) (length (finStep (k (x n)) (p n+1))) := by
  obtain ⟨U,hU⟩ := prefix_cut_exists hX
  apply h.grid.system.sandwich_readout (rowArray_regular hk)
    (rowArray_progressive hk hp) (point_size hk hp)
    (cutWindow.positive hU hU.sites) (fun j => z j n)
  · exact ⟨hX.1.choose,hX.1.choose_spec,fun j hj _ hn => hn (h.cap hk hp (hz j n) hj.2)⟩
  intro ν hv
  obtain ⟨t,_,hti,ht⟩ := h.exclude_fixed hk hp hv
  exact ⟨t,hti,fun j _ htj hn => hn (ht j htj _ (hz j n))⟩

/-- The graph may use a site-dependent row and level. No separate
hypothesis ruling out a bad divergent graph is needed. -/
theorem PeakReadings.mesh_graph (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hz : PeakMesh k G H p z) (hX : i ∈ StrictLimitPoints X)
    (d : Point δ → ℕ)
    (hd : ∀ a, ∃ t < i, ∀ j ∈ X, t < j → j < i → a ≤ d j) :
    HasTrueCofinality (frame (fun j => rowArray k (z j (d j)))
      (cutWindow (X ∩ Iio i) i hX.1)) (length τ) := by
  obtain ⟨U,hU⟩ := prefix_cut_exists hX
  apply h.traversal hk hp hw (cutWindow.positive hU hU.sites)
    (point_size hk hp) id d (fun j => z j (d j))
  · exact ⟨hX.1.choose,hX.1.choose_spec,fun j hj _ hn => hn ⟨hj.2,hz j _⟩⟩
  · exact fun t ht => ⟨t,ht,fun j _ htj hn => hn htj⟩
  intro a
  obtain ⟨t,ht,ha⟩ := hd a
  exact ⟨t,ht,fun j hj htj hn => hn (ha j hj.1 htj hj.2)⟩

end InfinitaryCombinatorics.PCF

/-!
# One uniterated tail ideal for the entire interpolated mesh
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
/-- Independent tails suffice: one lower station and one fixed natural
height, not a height depending on the station. The product lives on
the actual array over X, not a two-stage surrogate for its spectrum. -/
theorem PeakReadings.mesh_rectangle (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hz : PeakMesh k G H p z) (hX : i ∈ StrictLimitPoints X) :
    HasTrueCofinality (frame (fun q : Point δ × ℕ => rowArray k (z q.1 q.2))
      (rowRectangle (cutWindow (X ∩ Iio i) i hX.1))) (length τ) := by
  obtain ⟨U,hU⟩ := prefix_cut_exists hX
  apply h.traversal hk hp hw (rowRectangle.proper (cutWindow.positive hU hU.sites))
    (rowArray_progressive hk hp) Prod.fst Prod.snd (fun q => z q.1 q.2)
  · refine ⟨0,hX.1.choose,hX.1.choose_spec,?_⟩
    exact fun j hj _ hn => hn (fun n _ hf => hf ⟨hj.2,hz j n⟩)
  · exact fun t ht => ⟨0,t,ht,fun _ _ htj hn => hn (fun _ _ hf => hf htj)⟩
  exact fun a => ⟨a,hX.1.choose,hX.1.choose_spec,
    fun _ _ _ hn => hn (fun _ hm hf => hf hm.le)⟩

end InfinitaryCombinatorics.PCF
