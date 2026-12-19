import InfinitaryCombinatorics.PCF.Sh805.PeakMeshExtension

/-!
# The first omitted terminal station controls a whole tail of heights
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
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
/-- Once the original terminal position has entered a generator, so
has every corresponding peak. -/
theorem PeakGeneratorGrid.down (h : PeakGeneratorGrid k μ G H p)
    (hj : j ∈ H) (hi : (j,0) ∈ G ν) (n : ℕ) :
    (j,p n+1) ∈ G ν :=
  h.system.transitive _ (j,0) hi (h.tail j hj n)

/-- One omission forces simultaneous avoidance at all later stations.
This argument needs no countable-completeness assumption on a law. -/
theorem PeakGeneratorGrid.first_omission (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hj : j ∈ H) (hn : (j,0) ∉ G ν) :
    ∃ d, ∀ n ≥ d, ∀ l ∈ H, j ≤ l → (l,p n+1) ∉ G ν := by
  obtain ⟨d,hd⟩ := missing_pure_tail hk hw h.system hn
  refine ⟨d,fun n hn' l hl hjl he => ?_⟩
  apply hd _ (hn'.trans (h.grows n).le)
  rcases hjl.eq_or_lt with rfl|hlt
  · exact he
  exact h.system.transitive _ (l,p n+1) he (h.nested l hl j hj hlt n)

/-- Every terminal trace on the retained grid is an initial segment. -/
theorem PeakGeneratorGrid.terminal_initial (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hj : j ∈ H) (hl : l ∈ H) (hjl : j ≤ l) (he : (l,0) ∈ G ν) :
    (j,0) ∈ G ν := by
  by_contra hn
  obtain ⟨d,hd⟩ := h.first_omission hk hw hj hn
  exact hd d le_rfl l hl hjl (h.down hl he d)

end InfinitaryCombinatorics.PCF

/-!
# One eventual generator identity simultaneously at every retained station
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
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
/-- The threshold depends on the tested generator but on neither
the station nor the law. Even generators above the ambient μ are
included. No single threshold for every generator is asserted. -/
theorem PeakGeneratorGrid.uniform_trace (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (ν : Cardinal.{u}) :
    ∃ d, ∀ n ≥ d, ∀ j ∈ H, ((j,p n+1) ∈ G ν ↔ (j,0) ∈ G ν) := by
  let S := {j ∈ H | (j,0) ∉ G ν}
  by_cases hs : S.Nonempty
  · let l := wellFounded_lt.min S hs
    have hl : l ∈ S := wellFounded_lt.min_mem S hs
    obtain ⟨d,hd⟩ := h.first_omission hk hw hl.1 hl.2
    refine ⟨d,fun n hn j hj => ⟨?_,fun he => h.down hj he n⟩⟩
    intro he
    by_contra hout
    exact hd n hn j hj (wellFounded_lt.min_le (show j ∈ S from ⟨hj,hout⟩)) he
  exact ⟨0,fun n _ j hj =>
    ⟨fun _ => Classical.byContradiction fun hn => hs ⟨j,hj,hn⟩,fun he => h.down hj he n⟩⟩

theorem PeakGeneratorGrid.same_trace (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (he : K.Eventually fun t => e t ∈ H) (hd : HeightDiverges K d')
    (ν : Cardinal.{u}) :
    K.Eventually fun t => ((e t,p (d' t)+1) ∈ G ν ↔ (e t,0) ∈ G ν) := by
  obtain ⟨a,ha⟩ := h.uniform_trace hk hw ν
  exact K.eventually_mono (K.eventually_and he (hd a))
    fun t ht => ha _ ht.2.le _ ht.1

end InfinitaryCombinatorics.PCF

/-!
# Transport of genuine cofinality by a single generator system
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
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
/-- It is enough to transport each generator separately modulo the
same proper ideal. No completeness or regularity of the law is used. -/
theorem JechSystem.readout_transport {A J : Type u} {a : A → Cardinal.{u}}
    {B : Cardinal.{u} → Set A} (h : JechSystem a B)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, #A < a t)
    (hi : ∀ t, #I < a t) (hj : ∀ t, #J < a t)
    (hK : K.IsProper) (e : I → J) (r : I → A) (q : J → A)
    (he : ∀ ν, K.Eventually fun l => (r l ∈ B ν ↔ q (e l) ∈ B ν)) :
    HasTrueCofinality (frame (a ∘ r) K) (length τ) ↔
      HasTrueCofinality (frame (a ∘ q) (K.pushforward e)) (length τ) := by
  rw [h.readout_iff hr hp hi hK r,h.readout_iff hr hp hj (hK.pushforward e) q]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨K.eventually_mono (K.eventually_and h₁ (he τ)) fun _ hh => hh.2.mp hh.1,
      fun ν hv => K.eventually_mono (K.eventually_and (h₂ ν hv) (he ν))
        fun _ hh hm => hh.1 (hh.2.mpr hm)⟩
  rintro ⟨h₁,h₂⟩
  exact ⟨K.eventually_mono (K.eventually_and
    ((K.pushforward_eventually_iff e _).mp h₁) (he τ)) fun _ hh => hh.2.mpr hh.1,
    fun ν hv => K.eventually_mono (K.eventually_and
      ((K.pushforward_eventually_iff e _).mp (h₂ ν hv)) (he ν))
      fun _ hh hm => hh.1 (hh.2.mp hm)⟩

end InfinitaryCombinatorics.PCF

/-!
# Same-law transfer from divergent peaks to the original terminal row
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
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
/-- Neither the terminal value nor an external cut has to be prescribed.
The index law need not be an ultrafilter and need not be a product law. -/
theorem PeakGeneratorGrid.marginal (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hs : ∀ y, #I < rowArray k y) (hK : K.IsProper)
    (he : K.Eventually fun t => e t ∈ H) (hd : HeightDiverges K d') :
    HasTrueCofinality (frame (fun t => finStep (k (e t)) (p (d' t)+1)) K) (length τ) ↔
      HasTrueCofinality (frame (horizontalRow k 0) (K.pushforward e)) (length τ) :=
  h.system.readout_transport (rowArray_regular hk) (rowArray_progressive hk hp)
    hs (PeakReadings.point_size hk hp) hK e (fun t => (e t,p (d' t)+1))
    (fun j => (j,0)) (h.same_trace hk hw he hd)

noncomputable section

/-- The table of the retained peaks, not the full array of finite rows. -/
def peakTable (k : Point δ → Cardinal.{u}) (p : ℕ → ℕ) (q : Point δ × ℕ) :=
  finStep (k q.1) (p q.2+1)

end

theorem PeakGeneratorGrid.fixed_column (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hW : W.IsProper) (he : W.Eventually fun q => q.2 = n) :
    HasTrueCofinality (frame (peakTable k p) W) (length τ) ↔
      HasTrueCofinality (frame (pairedRow k (fun _ => p n)) (W.pushforward Prod.fst))
        (length τ) := by
  refine h.system.readout_transport (rowArray_regular hk) (rowArray_progressive hk hp)
    (rowArray_progressive hk hp) (PeakReadings.point_size hk hp)
    hW Prod.fst (fun t => (t.1,p t.2+1)) (fun j => (j,p n+1)) ?_
  intro ν
  exact W.eventually_mono he fun q hq => by simp only [hq]

end InfinitaryCombinatorics.PCF

/-!
# Refining an arbitrary site ultrafilter with a prescribed mixed support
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
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
theorem PeakGeneratorGrid.divergent_graph (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hu : U.IsProper) (he : U.Eventually (· ∈ H)) {f : Point δ → ℕ}
    (hd : HeightDiverges U f) :
    HasTrueCofinality (frame (pairedRow k (p ∘ f)) U) (length τ) ↔
      HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) := by
  have ht := h.marginal (e := fun t => t) (τ := τ) hk hp hw
    (PeakReadings.point_size hk hp) hu he hd
  rw [Ideal.pushforward_id] at ht
  exact ht

/-- The support need not contain a graph divergent modulo U. Use a joint
law above the uniform rectangular tail and recover the exact marginal. -/
theorem lift_peak_support {R : Set (Point δ × ℕ)} (hu : U.IsUltrafilterDual)
    (he : ∀ a : ℕ, U.Eventually fun j => ∃ n > a, (j,n) ∈ R) :
    ∃ W : Ideal (Point δ × ℕ), W.IsUltrafilterDual ∧ W.Eventually (· ∈ R) ∧
      W.pushforward Prod.fst = U ∧ HeightDiverges W Prod.snd := by
  have hn : ¬ (rowRectangle U).Small (· ∈ R) := by
    rintro ⟨a,ha⟩
    apply hu.1.not_eventually_of_forall_not _ (U.eventually_and (he a) ha)
    rintro j ⟨⟨n,hna,hjn⟩,hj⟩
    exact hj n hna hjn
  obtain ⟨W,hW,hle,hc⟩ := (SetIdeal.positive_iff_ultra (rowRectangle U) R).mp hn
  refine ⟨W,hW,hc,coupling_marginal (hW.1.pushforward Prod.fst) hu
    (rowRectangle.fst_le hle),fun a => ?_⟩
  exact hle _ ⟨a,U.eventually_of_forall fun _ _ h hn => hn h⟩

end InfinitaryCombinatorics.PCF

/-!
# Exact mixed spectrum of every subrelation on the peak grid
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
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
/-- Any support on the grid splits into a fixed-height case and a
terminal case. The latter uses one and the same site law at all thresholds. -/
theorem PeakGeneratorGrid.mixed_spectrum (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    {R : Set (Point δ × ℕ)} (hR : ∀ q ∈ R, q.1 ∈ H) :
    OnSupport (peakTable k p) R τ ↔
      (∃ n, OnSupport (pairedRow k (fun _ => p n)) {j | (j,n) ∈ R} τ) ∨
      ∃ U : Ideal (Point δ), U.IsUltrafilterDual ∧
        (∀ a : ℕ, U.Eventually fun j => ∃ n > a, (j,n) ∈ R) ∧
        HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) := by
  constructor
  · rintro ⟨W,hW,hn,ht⟩
    have hr : W.Eventually (· ∈ R) := (hW.small_or_compl_small _).resolve_left hn
    have hu := hW.pushforward Prod.fst
    by_cases hc : ∃ n, W.Eventually fun q => q.2 = n
    · obtain ⟨n,hc⟩ := hc
      left
      refine ⟨n,_,hu,fun hs => (hu.small_iff_not_eventually _).mp hs ?_,
        (h.fixed_column hk hp hW.1 hc).mp ht⟩
      exact W.eventually_mono (W.eventually_and hr hc) fun q hq => by
        change (q.1,n) ∈ R
        rw [← hq.2]
        exact hq.1
    have hd : HeightDiverges W Prod.snd :=
      (hW.pushforward Prod.snd).eventually_nat_lt_of_forall_ne_excludePoint
        fun n hn => hc ⟨n,(hW.pushforward_eq_excludePoint_iff_eventually_eq _ _).mp hn⟩
    have he : W.Eventually fun q => q.1 ∈ H := W.eventually_mono hr hR
    exact Or.inr ⟨_,hu,fun a => W.eventually_mono (W.eventually_and hr (hd a))
      (fun q hq => ⟨q.2,hq.2,hq.1⟩),
      (h.marginal hk hp hw (rowArray_progressive hk hp) hW.1 he hd).mp ht⟩
  rintro (⟨n,U,hu,hn,ht⟩ | ⟨U,hu,he,ht⟩)
  · let r : Point δ → Point δ × ℕ := fun j => (j,n)
    have hW := hu.pushforward r
    have hc : (U.pushforward r).Eventually fun q => q.2 = n :=
      U.eventually_of_forall fun _ => rfl
    refine ⟨_,hW,hn,(h.fixed_column hk hp hW.1 hc).mpr ?_⟩
    rw [Ideal.pushforward_comp]
    change HasTrueCofinality (frame (pairedRow k (fun _ => p n)) (U.pushforward (fun j => j)))
      (length τ)
    rwa [Ideal.pushforward_id]
  obtain ⟨W,hW,hc,heq,hd⟩ := lift_peak_support hu he
  have hj : W.Eventually fun q => q.1 ∈ H := W.eventually_mono hc hR
  refine ⟨W,hW,fun hs => (hW.small_iff_not_eventually _).mp hs hc,
    (h.marginal hk hp hw (rowArray_progressive hk hp) hW.1 hj hd).mpr ?_⟩
  rwa [heq]

end InfinitaryCombinatorics.PCF

/-!
# The exact spectrum of a cofinal peak rectangle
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
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
/-- Arbitrary subfamilies of stations and arbitrary cofinal peak sets.
No boundedness or cofinality assumption on the set of stations is needed. -/
theorem PeakGeneratorGrid.rectangle_spectrum (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hX : X ⊆ H) (hZ : IsCofinal Z) :
    OnSupport (peakTable k p) (X ×ˢ Z) τ ↔
      (∃ n ∈ Z, OnSupport (pairedRow k (fun _ => p n)) X τ) ∨
        OnSupport (horizontalRow k 0) X τ := by
  rw [h.mixed_spectrum hk hp hw (R := X ×ˢ Z) (fun _ hq => hX hq.1)]
  constructor
  · rintro (⟨n,U,hu,hn,ht⟩ | ⟨U,hu,he,ht⟩)
    · have hx : U.Eventually fun j => j ∈ X ∧ n ∈ Z :=
        (hu.small_or_compl_small _).resolve_left hn
      have hz : n ∈ Z := Classical.byContradiction fun hz =>
        hu.1.not_eventually_of_forall_not (fun _ h => hz h.2) hx
      exact Or.inl ⟨n,hz,U,hu,fun hs => hn (U.subset_small hs (fun _ h => h.1)),ht⟩
    right
    refine ⟨U,hu,fun hs => (hu.small_iff_not_eventually _).mp hs ?_,ht⟩
    exact U.eventually_mono (he 0) fun _ ⟨_,_,hx⟩ => hx.1
  rintro (⟨n,hz,U,hu,hn,ht⟩ | ⟨U,hu,hn,ht⟩)
  · exact Or.inl ⟨n,U,hu,fun hs => hn (U.subset_small hs fun _ hi => ⟨hi,hz⟩),ht⟩
  refine Or.inr ⟨U,hu,fun a => ?_,ht⟩
  obtain ⟨n,hz,ha⟩ := hZ (a+1)
  exact U.eventually_mono ((hu.small_or_compl_small _).resolve_left hn)
    fun _ hj => ⟨n,ha,hj,hz⟩

end InfinitaryCombinatorics.PCF
