import InfinitaryCombinatorics.PCF.Sh805.PeakJointLaw
import InfinitaryCombinatorics.PCF.Sh805.PeakSpectrumColours

/-!
# Limits of readouts with the same true value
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
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}

/-- The outer ideal may have arbitrarily many coordinates. This is
not an appeal to a theorem about equal factors requiring a small outer
domain. The limit is taken on the *same* inner domain. -/
theorem JechSystem.readout_fubini {A : Type u} {a : A → Cardinal.{u}}
    {B : Cardinal.{u} → Set A} (h : JechSystem a B)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, #A < a t) (hi : ∀ t, #I < a t)
    {Y : Type*} {D : Ideal Y} {V : Y → Ideal I} (hD : D.IsProper)
    (hv : ∀ y, (V y).IsProper) (r : I → A)
    (ht : ∀ y, HasTrueCofinality (frame (a ∘ r) (V y)) (length τ)) :
    HasTrueCofinality (frame (a ∘ r) (D.fubini V)) (length τ) := by
  have hK : (D.fubini V).IsProper := by
    intro hs
    exact hD.not_eventually_of_forall_not (P := fun y => (V y).Small (fun _ => True))
      (fun y => hv y) hs
  have ha (y : Y) := (h.readout_iff hr hp hi (hv y) r).mp (ht y)
  exact (h.readout_iff hr hp hi hK r).mpr
    ⟨D.eventually_of_forall fun y => (ha y).1,
     fun ν hn => D.eventually_of_forall fun y => (ha y).2 ν hn⟩

end InfinitaryCombinatorics.PCF

/-!
# A genuine common law for every decreasing sequence of supports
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
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
/-- The laws giving the value on successive supports may be unrelated.
A single law sees them all by taking a free height limit. -/
theorem JechSystem.readout_compact {A : Type u} {a : A → Cardinal.{u}}
    {B : Cardinal.{u} → Set A} (h : JechSystem a B)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, #A < a t) (hi : ∀ t, #I < a t)
    (r : I → A) {F : ℕ → Set I} (hf : Antitone F) :
    (∀ n, OnSupport (a ∘ r) (F n) τ) ↔
      ∃ K : Ideal I, K.IsUltrafilterDual ∧ (∀ n, K.Eventually (· ∈ (F n))) ∧
        HasTrueCofinality (frame (a ∘ r) K) (length τ) := by
  constructor
  · intro ht
    choose V hv hn hv' using ht
    have hc : IsCofinal (univ : Set ℕ) := fun n => ⟨n,mem_univ _,le_rfl⟩
    obtain ⟨L,hL,hl⟩ := exists_ultrafilterDual_ideal_extending _ (heightFr_proper.{u} hc)
    let D (n : ULift.{u} ℕ) := V n.down
    refine ⟨L.fubini D,hL.fubini D (fun n => hv n.down),?_,
      h.readout_fubini hr hp hi hL.1 (fun n => (hv n.down).1) r (fun n => hv' n.down)⟩
    intro n
    refine (Ideal.fubini_eventually_iff _ _ _).mpr
      (L.eventually_mono ((freeHeights_of_extends hL hl).tail n) ?_)
    exact fun m hm => (V m.down).eventually_mono
      (((hv m.down).small_or_compl_small _).resolve_left (hn m.down)) fun _ he => hf hm he
  rintro ⟨K,hK,he,ht⟩ n
  exact ⟨K,hK,fun hs => (hK.small_iff_not_eventually _).mp hs (he n),ht⟩

end InfinitaryCombinatorics.PCF

/-!
# The boundary of a mixed peak support and its projection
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
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
/-- Delete bounded heights from a relation. -/
def peakTail (R : Set (Point δ × ℕ)) (a : ℕ) :=
  {q ∈ R | a < q.2}

/-- Project *after* deleting bounded heights; a member need not have
an infinite fibre. -/
def peakProjection (R : Set (Point δ × ℕ)) (a : ℕ) :=
  {j | ∃ n > a, (j,n) ∈ R}

theorem peakTail_antitone (R : Set (Point δ × ℕ)) : Antitone (peakTail R) :=
  fun _ _ hab _ hq => ⟨hq.1,hab.trans_lt hq.2⟩

theorem peakProjection_antitone (R : Set (Point δ × ℕ)) :
    Antitone (peakProjection R) := by
  rintro _ _ hab _ ⟨n,hn,he⟩
  exact ⟨n,hab.trans_lt hn,he⟩

theorem PeakGeneratorGrid.terminal_projection (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) :
    (∀ a, OnSupport (horizontalRow k 0) (peakProjection R a) τ) ↔
      ∃ U : Ideal (Point δ), U.IsUltrafilterDual ∧ (∀ a, U.Eventually (· ∈ (peakProjection R a))) ∧
        HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) :=
  h.system.readout_compact (rowArray_regular hk) (rowArray_progressive hk hp)
    (PeakReadings.point_size hk hp) (fun j => (j,0)) (peakProjection_antitone R)

theorem PeakGeneratorGrid.table_projection (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) :
    (∀ a, OnSupport (peakTable k p) (peakTail R a) τ) ↔
      ∃ W : Ideal (Point δ × ℕ), W.IsUltrafilterDual ∧
        (∀ a, W.Eventually (· ∈ (peakTail R a))) ∧
        HasTrueCofinality (frame (peakTable k p) W) (length τ) :=
  h.system.readout_compact (rowArray_regular hk) (rowArray_progressive hk hp)
    (rowArray_progressive hk hp) (fun q => (q.1,p q.2+1)) (peakTail_antitone R)

end InfinitaryCombinatorics.PCF

/-!
# Commuting all upper-height spectra with projection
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
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
/-- Exact boundary operation on spectra. Neither side requires a single
ultrafilter to have been specified for all the thresholds. No cutoff μ
on the value and no uniformity assumption on the support. -/
theorem PeakGeneratorGrid.boundary (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ q ∈ R, q.1 ∈ H) :
    (∀ a, OnSupport (peakTable k p) (peakTail R a) τ) ↔
      ∀ a, OnSupport (horizontalRow k 0) (peakProjection R a) τ := by
  rw [h.table_projection hk hp,h.terminal_projection hk hp]
  constructor
  · rintro ⟨W,hW,he,ht⟩
    have hj : W.Eventually fun q => q.1 ∈ H :=
      W.eventually_mono (he 0) fun _ hq => hr _ hq.1
    have hd : HeightDiverges W Prod.snd :=
      fun a => W.eventually_mono (he a) fun _ hq => hq.2
    exact ⟨_,hW.pushforward Prod.fst,fun a => W.eventually_mono (he a)
      (fun q hq => ⟨q.2,hq.2,hq.1⟩),
      (h.marginal hk hp hw (rowArray_progressive hk hp) hW.1 hj hd).mp ht⟩
  rintro ⟨U,hu,he,ht⟩
  obtain ⟨W,hW,hc,heq,hd⟩ := lift_peak_support hu (R := R) he
  have hj : W.Eventually fun q => q.1 ∈ H := W.eventually_mono hc hr
  refine ⟨W,hW,fun a => W.eventually_and hc (hd a),
    (h.marginal hk hp hw (rowArray_progressive hk hp) hW.1 hj hd).mpr ?_⟩
  rwa [heq]

theorem PeakGeneratorGrid.split_boundary (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ q ∈ R, q.1 ∈ H) :
    OnSupport (peakTable k p) R τ ↔
      (∃ n, OnSupport (pairedRow k (fun _ => p n)) {j | (j,n) ∈ R} τ) ∨
      ∀ a, OnSupport (peakTable k p) (peakTail R a) τ := by
  rw [h.boundary hk hp hw hr,h.terminal_projection hk hp]
  exact h.mixed_spectrum hk hp hw hr

end InfinitaryCombinatorics.PCF

/-!
# Fixed numerical colours on arbitrary index spaces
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
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
theorem PeakGeneratorGrid.fixed_readout (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hs : ∀ y, #I < rowArray k y) (hK : K.IsProper)
    (he : K.Eventually fun l => p (d' l) = p n) :
    HasTrueCofinality (frame (fun l => finStep (k (e l)) (p (d' l)+1)) K) (length τ) ↔
      HasTrueCofinality (frame (pairedRow k (fun _ => p n)) (K.pushforward e))
        (length τ) := by
  refine h.system.readout_transport (rowArray_regular hk) (rowArray_progressive hk hp)
    hs (PeakReadings.point_size hk hp)
    hK e (fun l => (e l,p (d' l)+1)) (fun j => (j,p n+1)) ?_
  intro ν
  exact K.eventually_mono he fun l hl => by simp only [hl]

theorem PeakGeneratorGrid.colour_support (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hs : ∀ y, #I < rowArray k y) (hK : K.IsUltrafilterDual)
    (he : K.Eventually fun l => e l ∈ X) (hf : K.Eventually fun l => p (d' l) = p n)
    (ht : HasTrueCofinality (frame (fun l => finStep (k (e l)) (p (d' l)+1)) K)
      (length τ)) :
    OnSupport (pairedRow k (fun _ => p n)) X τ := by
  have hu := hK.pushforward e
  exact ⟨_,hu,fun hn => (hu.small_iff_not_eventually _).mp hn he,
    (h.fixed_readout hk hp hs hK.1 hf).mp ht⟩

theorem PeakSeparation.colour_lt_impossible (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hv : τ < μ)
    (ho : OnSupport (pairedRow k (fun _ => p n)) H τ)
    (hi : OnSupport (pairedRow k (fun _ => p m)) (C ∩ Ioi t) τ)
    (hlt : p n < p m) : False := by
  obtain ⟨l,hl,he⟩ := h.low_contained hd hk hp hg hv ho
  obtain ⟨U,hu,hn,ht⟩ := hi
  have ha := U.eventually_and ((hu.small_or_compl_small _).resolve_left hn)
    (pairedRow_generator hk hp h.system hu ht)
  exact hu.1.not_eventually_of_forall_not (fun j hj =>
    hs j hj.1.1 hj.1.2 l hl n (p m) hlt (he hj.2)) ha

end InfinitaryCombinatorics.PCF

/-!
# Which colour does each extension of the law read?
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
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
/-- Both laws in this test may be completely unrelated. The same
sub-μ label cannot identify different numerical peak heights. -/
theorem PeakSeparation.colour_eq (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hv : τ < μ)
    (ho : OnSupport (pairedRow k (fun _ => p n)) (H ∩ (C ∩ Ioi t)) τ)
    (hi : OnSupport (pairedRow k (fun _ => p m)) (H ∩ (C ∩ Ioi t)) τ) :
    p n = p m :=
  le_antisymm (le_of_not_gt (hs.colour_lt_impossible h hd hk hp hg hv
    (hi.mono inter_subset_left) (ho.mono inter_subset_right)))
    (le_of_not_gt (hs.colour_lt_impossible h hd hk hp hg hv
      (ho.mono inter_subset_left) (hi.mono inter_subset_right)))

/-- Test an arbitrary ultrafilter extension, **not** just a law on a graph.
The alternative records the actual height or divergence of that extension. -/
theorem PeakGeneratorGrid.inspect (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hz : ∀ y, #I < rowArray k y) (hK : K.IsProper)
    (he : K.Eventually fun l => e l ∈ H ∩ X)
    (ht : HasTrueCofinality (frame (fun l => finStep (k (e l)) (p (d' l)+1)) K)
      (length τ)) (hJ : J.IsUltrafilterDual) (hl : K.Le J) :
    (∃ n, (J.Eventually fun l => p (d' l) = p n) ∧
      OnSupport (pairedRow k (fun _ => p n)) (H ∩ X) τ) ∨
    (HeightDiverges J d' ∧ OnSupport (horizontalRow k 0) X τ) := by
  have ht' := h.system.readout_extend (rowArray_regular hk) (rowArray_progressive hk hp)
    hz hK hJ.1 hl (fun l => (e l,p (d' l)+1)) (τ := τ) ht
  have he' : J.Eventually fun l => e l ∈ H ∩ X := hl _ he
  by_cases hc : ∃ n, J.Eventually fun l => d' l = n
  · obtain ⟨n,hn⟩ := hc
    have hq : J.Eventually fun l => p (d' l) = p n :=
      J.eventually_mono hn fun _ hv => congrArg p hv
    exact Or.inl ⟨n,hq,h.colour_support hk hp hz hJ he' hq ht'⟩
  have hd : HeightDiverges J d' :=
    (hJ.pushforward d').eventually_nat_lt_of_forall_ne_excludePoint
      fun n hn => hc ⟨n,(hJ.pushforward_eq_excludePoint_iff_eventually_eq _ _).mp hn⟩
  have hu := hJ.pushforward e
  have hf : J.Eventually fun l => e l ∈ H := J.eventually_mono he' fun _ hi => hi.1
  have hx : J.Eventually fun l => e l ∈ X := J.eventually_mono he' fun _ hi => hi.2
  exact Or.inr ⟨hd,_,hu,fun hn => (hu.small_iff_not_eventually _).mp hn hx,
    (h.marginal hk hp hw hz hJ.1 hf hd).mp ht'⟩

end InfinitaryCombinatorics.PCF

/-!
# Rigidity on the original ideal, not merely on some ultra extension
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
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
/-- Terminal membership detects divergence for the original proper
ideal. The terminal witness on the right need not have been chosen as a
projection, or even supported on H. -/
theorem PeakSeparation.divergent_iff (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hg : StrictMono k) (hv : τ < μ)
    (hz : ∀ y, #I < rowArray k y) (hK : K.IsProper)
    (he : K.Eventually fun l => e l ∈ H ∩ (C ∩ Ioi t))
    (ht : HasTrueCofinality (frame (fun l => finStep (k (e l)) (p (d' l)+1)) K)
      (length τ)) :
    HeightDiverges K d' ↔ OnSupport (horizontalRow k 0) (C ∩ Ioi t) τ := by
  have hext := fun {J : Ideal I} hJ hl =>
    h.inspect hk hp hw hz hK he ht (J := J) hJ hl
  constructor
  · intro hd'
    obtain ⟨J,hJ,hl⟩ := exists_ultrafilterDual_ideal_extending K hK
    rcases hext hJ hl with ⟨n,hf,_⟩|⟨_,hu⟩
    · exfalso
      have ha : J.Eventually fun l => p n < d' l := hl _ (hd' (p n))
      exact hJ.1.not_eventually_of_forall_not (fun l hx =>
        (hx.1.trans (h.grows (d' l))).ne hx.2.symm) (J.eventually_and ha hf)
    exact hu
  intro hu a
  apply (Ideal.eventually_iff_forall_ultrafilterDual_extension _ _).mpr
  intro J hJ hl
  rcases hext hJ hl with ⟨n,_,ho⟩|⟨hd',_⟩
  · exact (hs.disjoint_terminal h hd hk hp hw hg hv (ho.mono inter_subset_left) hu).elim
  exact hd' a

theorem PeakSeparation.fixed_of_nonterminal (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hg : StrictMono k) (hv : τ < μ)
    (hz : ∀ y, #I < rowArray k y) (hK : K.IsProper)
    (he : K.Eventually fun l => e l ∈ H ∩ (C ∩ Ioi t))
    (ht : HasTrueCofinality (frame (fun l => finStep (k (e l)) (p (d' l)+1)) K)
      (length τ)) (hn : ¬ OnSupport (horizontalRow k 0) (C ∩ Ioi t) τ) :
    ∃ n, K.Eventually fun l => p (d' l) = p n := by
  obtain ⟨J,hJ,hl⟩ := exists_ultrafilterDual_ideal_extending K hK
  obtain ⟨n,_,ho⟩ := (h.inspect hk hp hw hz hK he ht hJ hl).resolve_right (fun he => hn he.2)
  refine ⟨n,(Ideal.eventually_iff_forall_ultrafilterDual_extension _ _).mpr ?_⟩
  intro V hV hf
  obtain ⟨m,hg',hi⟩ := (h.inspect hk hp hw hz hK he ht hV hf).resolve_right
    (fun he => hn he.2)
  exact V.eventually_mono hg' fun _ hq => hq.trans (hs.colour_eq h hd hk hp hg hv hi ho)

end InfinitaryCombinatorics.PCF

/-!
# The complete test for a genuine sub-μ readout on a late grid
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
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
/-- Necessary and sufficient, even for a non-ultra ideal. In the
fixed branch the numerical colour p(n), not necessarily the index n,
is fixed. Both branches use the very same marginal. -/
theorem PeakSeparation.readout_iff (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hg : StrictMono k) (hv : τ < μ)
    (hz : ∀ y, #I < rowArray k y) (hK : K.IsProper)
    (he : K.Eventually fun l => e l ∈ H ∩ (C ∩ Ioi t)) :
    HasTrueCofinality (frame (fun l => finStep (k (e l)) (p (d' l)+1)) K) (length τ) ↔
      (∃ n, (K.Eventually fun l => p (d' l) = p n) ∧
        HasTrueCofinality (frame (pairedRow k (fun _ => p n)) (K.pushforward e))
          (length τ)) ∨
      (HeightDiverges K d' ∧
        HasTrueCofinality (frame (horizontalRow k 0) (K.pushforward e)) (length τ)) := by
  have hj : K.Eventually fun l => e l ∈ H := K.eventually_mono he fun _ hi => hi.1
  constructor
  · intro ht
    by_cases hh : OnSupport (horizontalRow k 0) (C ∩ Ioi t) τ
    · have ha := (hs.divergent_iff h hd hk hp hw hg hv hz hK he ht).mpr hh
      exact Or.inr ⟨ha,(h.marginal hk hp hw hz hK hj ha).mp ht⟩
    obtain ⟨n,hn⟩ := hs.fixed_of_nonterminal h hd hk hp hw hg hv hz hK he ht hh
    exact Or.inl ⟨n,hn,(h.fixed_readout hk hp hz hK hn).mp ht⟩
  rintro (⟨n,hn,hv'⟩ | ⟨ha,hv'⟩)
  · exact (h.fixed_readout hk hp hz hK hn).mpr hv'
  exact (h.marginal hk hp hw hz hK hj ha).mpr hv'

/-- Membership in the ambient late terminal spectrum suffices to
decide a boundary point, even when R is very sparse. -/
theorem PeakSeparation.boundary_iff (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hg : StrictMono k) (hv : τ < μ)
    (hr : ∀ q ∈ R, q.1 ∈ H ∩ (C ∩ Ioi t)) :
    (∀ a, OnSupport (peakTable k p) (peakTail R a) τ) ↔
      OnSupport (peakTable k p) R τ ∧ OnSupport (horizontalRow k 0) (C ∩ Ioi t) τ := by
  have hj : ∀ q ∈ R, q.1 ∈ H := fun q hq => (hr q hq).1
  constructor
  · intro ha
    have hb := (h.boundary hk hp hw hj).mp ha 0
    refine ⟨(ha 0).mono (fun _ hq => hq.1),hb.mono ?_⟩
    rintro j ⟨n,_,hn⟩
    exact (hr (j,n) hn).2
  rintro ⟨hsup,hte⟩
  rcases (h.split_boundary hk hp hw hj).mp hsup with ⟨n,ho⟩|ha
  · exact (hs.disjoint_terminal h hd hk hp hw hg hv
      (ho.mono (fun j hn => hj (j,n) hn)) hte).elim
  exact ha

end InfinitaryCombinatorics.PCF
