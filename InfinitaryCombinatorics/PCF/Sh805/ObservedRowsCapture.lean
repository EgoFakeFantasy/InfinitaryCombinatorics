import InfinitaryCombinatorics.PCF.Sh805.CanonicalSelfRows
import InfinitaryCombinatorics.PCF.Sh805.CountablePanelLift

/-!
# Allow the source of an original finite row to differ from the stationary observing set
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
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
/-- S is used for observations, X for input. An input need not be a self
address or even a limit point, and X may fail to be stationary. -/
structure ObservedColumn (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (S X : Set (Point δ)) (d n : ℕ) : Prop where
  observer : SelfRowCap k μ G S d
  late : d < n
  rows : ∀ τ < μ, OnSupport (pairedRow k (fun _ => n)) X τ →
    τ ∈ range (pairedRow k (fun _ => n))
  cover : ∀ i ∈ S, ∀ j ∈ X, j < i → (j,n+1) ∈ G (horizontalRow k 0 i)

theorem ObservedColumn.restrict (h : ObservedColumn k μ G S X d n)
    (hy : Y ⊆ X) : ObservedColumn k μ G S Y d n :=
  ⟨h.observer,h.late,fun τ hv ht => h.rows τ hv (ht.mono hy),
    fun i hi j hj => h.cover i hi j (hy hj)⟩

theorem ObservedColumn.finite_height (h : ObservedColumn k μ G S X d n)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hi : i ∈ S) (ht : OnSupport (pairedRow k (fun _ => n)) (X ∩ Iio i) τ)
    (hl : k i < τ) : ∃ m ≥ n, τ = finStep (k i) (m+1) := by
  have hb : τ ≤ horizontalRow k 0 i := by
    obtain ⟨U,hu,hs,hv⟩ := ht
    have he := (hu.small_or_compl_small _).resolve_left hs
    exact pairedRow_le_of_generator hk hp h.observer.system hu hv
      (U.eventually_mono he fun j hj => h.cover i hi j hj.1 hj.2)
  have he : horizontalRow k 0 i < finStep (omegaStep (k i)) (n+1) :=
    finStep_strictMono _ (Nat.succ_lt_succ ((Nat.zero_le d).trans_lt h.late))
  exact finite_level_of_row (h.observer.plateau.singular _ hi) hl (hb.trans_lt he)
    (h.rows _ (hb.trans_lt (h.observer.below _ hi)) (ht.mono inter_subset_left))

theorem TailRowLevel.mono (h : TailRowLevel k Y i n m)
    (hy : Y ⊆ X) : TailRowLevel k X i n m := by
  obtain ⟨U,hU,ht⟩ := h
  exact ⟨U,hU.enlarge hy,ht⟩

end InfinitaryCombinatorics.PCF

/-!
# Finite ceilings on arbitrary source prefixes, without a stationary source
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
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
theorem ObservedColumn.exists_height (h : ObservedColumn k μ G S X d n)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hl : i ∈ StrictLimitPoints X) :
    ∃ m ≥ n, TailRowLevel k X i n m := by
  obtain ⟨U,hu⟩ := prefix_cut_exists hl
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun j => finStep_regular (hk j) n) hu.ultra
  have hb := hu.lower hc hg (h.observer.limit _ hi) (h.observer.plateau.singular _ hi)
    (fun t => finStep_regular (hk t) n) (fun _ => lt_finStep_succ _ n) ht
  obtain ⟨m,hm,rfl⟩ := h.finite_height hk hp hi
    ⟨U,hu.ultra,fun hn => (hu.ultra.small_iff_not_eventually _).mp hn hu.sites,ht⟩ hb
  exact ⟨m,hm,U,hu,ht⟩

/-- Any one realized height suffices. In particular this also bounds
simultaneously the responses to all further restrictions of the input. -/
theorem ObservedColumn.ceiling (h : ObservedColumn k μ G S X d n)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hi : i ∈ S) (he : TailRowLevel k X i n m) :
    ∃ r : ℕ, ∀ q, TailRowLevel k X i n q → q ≤ r := by
  have hs {q} (hh : TailRowLevel k X i n q) :
      OnSupport (pairedRow k (fun _ => n)) (X ∩ Iio i) (finStep (k i) (q+1)) := by
    obtain ⟨U,hu,ht⟩ := hh
    exact ⟨U,hu.ultra,fun hn => (hu.ultra.small_iff_not_eventually _).mp hn hu.sites,ht⟩
  have hx : (X ∩ Iio i).Nonempty := by
    obtain ⟨U,hu,_⟩ := he
    by_contra hn
    exact hu.ultra.1.not_eventually_of_forall_not (fun j hj => hn ⟨j,hj⟩) hu.sites
  obtain ⟨τ,hτ,hmax,_⟩ := support_maximum (a := pairedRow k (fun _ => n))
    (fun j => finStep_regular (hk j) n) (fun j => (hp j).trans (lt_finStep_succ _ n)) hx
  obtain ⟨r,_,heq⟩ := h.finite_height hk hp hi hτ
    ((lt_finStep_succ _ m).trans_le (hmax _ (hs he)))
  exact ⟨r,fun s hy => Nat.le_of_succ_le_succ
    ((finStep_strictMono _).le_iff_le.mp ((hmax _ (hs hy)).trans_eq heq))⟩

end InfinitaryCombinatorics.PCF

/-!
# Synchronizing the maximum response to one cofinal input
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
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
/-- Use the original row of height m on the observers but substitute
the actual n-row witnesses on X. No exclusion of points of X outside S. -/
theorem ObservedColumn.substitute (h : ObservedColumn k μ G S X d n)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hm : n ≤ m) (ha : A ⊆ S)
    (he : ∀ j ∈ A, TailRowLevel k X j n m) (hU : CutLaw A i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length τ)) :
    ∃ r ≥ m, τ = finStep (k i) (r+1) ∧ TailRowLevel k X i n r := by
  obtain ⟨W,hW,hv⟩ := hU.substitute_height hk hp he ht
  obtain ⟨r,hr,hr'⟩ := h.observer.law_height hk hp hg hc hi (h.late.trans_le hm)
    (hU.enlarge ha) ht
  exact ⟨r,hr,hr',W,hW,hr' ▸ hv⟩

theorem ObservedColumn.lift_response (h : ObservedColumn k μ G S X d n)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hm : n ≤ m)
    (hl : i ∈ StrictLimitPoints {j ∈ S | TailRowLevel k X j n m}) :
    ∃ r ≥ m, TailRowLevel k X i n r := by
  obtain ⟨U,hU⟩ := prefix_cut_exists hl
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => m))
    (fun j => finStep_regular (hk j) m) hU.ultra
  obtain ⟨r,hr,_,hv⟩ := h.substitute (A := {j ∈ S | TailRowLevel k X j n m})
    hk hp hg hc hi hm (fun _ hj => hj.1)
    (fun _ hj => hj.2) hU ht
  exact ⟨r,hr,hv⟩

/-- The maximum response m is seen at every observing station on
one club, and is attained using precisely the specified input X. -/
def ObservedPeak (k : Point δ → Cardinal.{u}) (S X : Set (Point δ)) (n m : ℕ) :=
  n ≤ m ∧ ∃ D : Set (Point δ), IsClub D ∧ ∀ i ∈ S ∩ D, RowPeak k X i n m

theorem ObservedColumn.peak (h : ObservedColumn k μ G S X d n)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hx : IsCofinal X) :
    ∃ m, ObservedPeak k S X n m := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  let Z (r) := {j ∈ S | TailRowLevel k X j n r}
  obtain ⟨D,hD,_,ha⟩ := recurrent_height_club hd hu h.observer.plateau.stationary Z
  let R := {r | n ≤ r ∧ (Z r ∩ D).Nonempty}
  obtain ⟨i,hi,hi',hil⟩ := stationary_meets_club h.observer.plateau.stationary
    (hD.inter hcf (strictLimitPoints_isClub hcf hx))
  obtain ⟨l,hl,hl'⟩ := h.exists_height hk hp hg hc hi hil
  have hr : R.Nonempty := ⟨l,hl,i,⟨hi,hl'⟩,hi'⟩
  obtain ⟨t,ht⟩ := h.ceiling hk hp hi hl'
  have hfin : R.Finite := by
    refine (finite_Iic t).subset ?_
    intro r hr'
    obtain ⟨q,hq,hq'⟩ := h.lift_response hk hp hg hc hi hr'.1 (ha r hr'.2 hi')
    exact hq.trans (ht q hq')
  obtain ⟨m,hm,hmax⟩ := Set.exists_max_image R id hfin hr
  refine ⟨m,hm.1,D,hD,?_⟩
  rintro j ⟨hj,hj'⟩
  have hle (r) (hr' : n ≤ r) (he : TailRowLevel k X j n r) : r ≤ m :=
    hmax r ⟨hr',j,⟨hj,he⟩,hj'⟩
  obtain ⟨r,hmr,he⟩ := h.lift_response hk hp hg hc hj hm.1 (ha m hm.2 hj')
  exact ⟨le_antisymm (hle _ (hm.1.trans hmr) he) hmr ▸ he,hle⟩

end InfinitaryCombinatorics.PCF

/-!
# The observed maximum fixes its own row on observers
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
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
/-- The true value is fixed for the original ideal U, so the observer
may later be restricted without changing the value. -/
theorem ObservedColumn.fixed (h : ObservedColumn k μ G S X d n)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hm : n ≤ m) (hj : RowPeak k X i n m)
    (ha : A ⊆ S) (hpeak : ∀ j ∈ A, TailRowLevel k X j n m) (hU : CutLaw A i U) :
    HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length (finStep (k i) (m+1))) := by
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => m))
    (fun j => finStep_regular (hk j) m) hU.ultra
  obtain ⟨r,hmr,he,hr⟩ := h.substitute hk hp hg hc hi hm ha hpeak hU ht
  have hre : r = m := le_antisymm (hj.2 _ (hm.trans hmr) hr) hmr
  subst r
  exact he ▸ ht

/-- A height seen as a maximum on *some* cofinal restriction of the
original sources. Subsets of the observers do not enter this definition. -/
def observedPalette (k : Point δ → Cardinal.{u}) (S X : Set (Point δ)) (n : ℕ) :=
  {m | ∃ Y ⊆ X, IsCofinal Y ∧ ObservedPeak k S Y n m}

theorem ObservedPeak.mono_height (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hs : PcfProject.Stationary S) (h : ObservedPeak k S Y n m)
    (h' : ObservedPeak k S X n r) (hy : Y ⊆ X) : m ≤ r := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  obtain ⟨D,hD,hp⟩ := h.2
  obtain ⟨E,hE,hq⟩ := h'.2
  obtain ⟨i,hi,hdi,hei⟩ := stationary_meets_club hs (hD.inter hcf hE)
  exact (hq i ⟨hi,hei⟩).2 m h.1 ((hp i ⟨hi,hdi⟩).1.mono hy)

end InfinitaryCombinatorics.PCF

/-!
# Finitely many possible maximum responses to all cofinal source refinements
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
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
theorem ObservedColumn.palette (h : ObservedColumn k μ G S X d n)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hx : IsCofinal X) :
    (observedPalette k S X n).Finite ∧ (observedPalette k S X n).Nonempty := by
  obtain ⟨r,hr⟩ := h.peak hd hu hk hp hg hc hx
  refine ⟨(finite_Iic r).subset ?_,r,X,Subset.rfl,hx,hr⟩
  rintro m ⟨Y,hy,_,hm⟩
  exact ObservedPeak.mono_height hd hu h.observer.plateau.stationary hm hr hy

/-- The finite responses use genuine witnesses on the input X, but
their fixed-row property is on the observers S ∩ D. -/
structure ObservedSchedule (k : Point δ → Cardinal.{u}) (S X D : Set (Point δ))
    (n : ℕ) : Prop where
  club : IsClub D
  finite : (observedPalette k S X n).Finite
  active : (observedPalette k S X n).Nonempty
  lower : ∀ m ∈ observedPalette k S X n, n ≤ m
  read : ∀ m ∈ observedPalette k S X n, ∀ i ∈ S ∩ D, TailRowLevel k X i n m
  fixed : ∀ m ∈ observedPalette k S X n, ∀ i ∈ S ∩ D, ∀ U, CutLaw (S ∩ D) i U →
    HasTrueCofinality (frame (pairedRow k (fun _ => m)) U)
      (length (finStep (k i) (m+1)))

theorem ObservedSchedule.thin (h : ObservedSchedule k S X D n)
    (he : E ⊆ D) (hE : IsClub E) : ObservedSchedule k S X E n := by
  have ha : S ∩ E ⊆ S ∩ D := fun _ hi => ⟨hi.1,he hi.2⟩
  exact ⟨hE,h.finite,h.active,h.lower,fun m hm _ hi => h.read m hm _ (ha hi),
    fun m hm _ hi U hU => h.fixed m hm _ (ha hi) U (hU.enlarge ha)⟩

end InfinitaryCombinatorics.PCF

/-!
# Fix the whole finite palette on a single observer club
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
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
theorem ObservedColumn.schedule (h : ObservedColumn k μ G S X d n)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hx : IsCofinal X) :
    ∃ D, ObservedSchedule k S X D n := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have aux (m : ℕ) : ∃ D : Set (Point δ), IsClub D ∧
      (m ∈ observedPalette k S X n → ∀ i ∈ S ∩ D, TailRowLevel k X i n m ∧
        ∀ U, CutLaw (S ∩ D) i U → HasTrueCofinality
          (frame (pairedRow k (fun _ => m)) U) (length (finStep (k i) (m+1)))) := by
    by_cases hm : m ∈ observedPalette k S X n
    · obtain ⟨Y,hy,_,hlo,D,hD,hm'⟩ := hm
      refine ⟨D,hD,fun _ i hi => ⟨(hm' _ hi).1.mono hy,fun U hU => ?_⟩⟩
      exact (h.restrict hy).fixed hk hp hg hc hi.1 hlo (hm' _ hi) inter_subset_left
        (fun _ hj => (hm' _ hj).1) hU
    exact ⟨univ,IsClub.univ,fun he => (hm he).elim⟩
  choose D hD hf using aux
  obtain ⟨hfin,hne⟩ := h.palette hd hu hk hp hg hc hx
  have ht (m) : S ∩ (⋂ j, D j) ⊆ S ∩ D m :=
    fun _ hi => ⟨hi.1,mem_iInter.mp hi.2 m⟩
  refine ⟨_,IsClub.iInter hcf hω hD,hfin,hne,?_,
    fun m hm i hi => (hf m hm i (ht m hi)).1,
    fun m hm i hi U hU => (hf m hm i (ht m hi)).2 U (hU.enlarge (ht m))⟩
  rintro m ⟨_,_,_,hl,_⟩
  exact hl

end InfinitaryCombinatorics.PCF

/-!
# Coverage of the input by the finite response palette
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
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
/-- The capturing observer must lie *strictly after* the given source.
The height belongs to the finite set picked before testing any source. -/
def CapturedByPeak (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (H : Set (Point δ))
    (F : Set ℕ) (n : ℕ) (j : Point δ) :=
  ∃ m ∈ F, ∃ i ∈ H, j < i ∧ (j,n+1) ∈ G (finStep (k i) (m+1))

/-- This works even after *any* club restriction of the observers.
If cofinally many inputs avoid every allowed height, use those inputs
themselves to define another maximum. -/
theorem ObservedColumn.capture (h : ObservedColumn k μ G S X d n)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (he : IsClub E) :
    ∃ t, ∀ j ∈ X, t < j → CapturedByPeak k G (S ∩ E) (observedPalette k S X n) n j := by
  let Y := {j ∈ X | ¬ CapturedByPeak k G (S ∩ E) (observedPalette k S X n) n j}
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  have hn : ¬ IsCofinal Y := by
    intro hy
    have hs : Y ⊆ X := fun _ hj => hj.1
    obtain ⟨m,hmax⟩ := (h.restrict hs).peak hd hu hk hp hg hc hy
    have hm : m ∈ observedPalette k S X n := ⟨Y,hs,hy,hmax⟩
    obtain ⟨D,hD,hp'⟩ := hmax.2
    obtain ⟨i,hi,hiE,hiD⟩ := stationary_meets_club h.observer.plateau.stationary
      (he.inter hcf hD)
    obtain ⟨U,hU,ht⟩ := (hp' i ⟨hi,hiD⟩).1
    have ha := U.eventually_and hU.sites (pairedRow_generator hk hp h.observer.system hU.ultra ht)
    exact hU.ultra.1.not_eventually_of_forall_not
      (fun _ hj => hj.1.1.2 ⟨m,hm,i,⟨hi,hiE⟩,hj.1.2,hj.2⟩) ha
  obtain ⟨t,ht⟩ := BddAbove.of_not_isCofinal hn
  exact ⟨t,fun j hj htl => Classical.byContradiction
    fun hf => htl.not_ge (ht (show j ∈ Y from ⟨hj,hf⟩))⟩

end InfinitaryCombinatorics.PCF

/-!
# All original eligible sites at once, on the unshifted tower branch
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
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
/-- Unlike the observer set S, the input includes every eligible
point in E, the original domain of the prefix maximum. -/
theorem RecurrentPrefixTower.observed (h : RecurrentPrefixTower k μ G E Q T V b)
    {f r : ℕ → ℕ} (hR : ReceiverData k μ C D G P r f) (hq : Q ⊆ E) (he : E ⊆ D)
    (ha : TowerAddresses k b T A id) (hs : S ⊆ A)
    (ho : SelfRowCap k μ G S d) (hn : d < n) :
    ObservedColumn k μ G S (terminalFloor k G E n) d n ∧
      S ⊆ terminalFloor k G E n := by
  have hAE := ha.sub.trans (h.sub.trans hq)
  refine ⟨⟨ho,hn,?_,?_⟩, (ho.plateau.sub_floor (hs.trans hAE)).trans
    (terminalFloor_mono hn.le)⟩
  · intro τ hv ht
    exact hR.rows n τ hv (ht.mono fun _ hj => hR.sub (he hj.1))
  intro i hi j hj hji
  have hval : horizontalRow k 0 i = b i := ha.value i (hs hi)
  have ht := (h.table.active i (h.active (ha.sub (hs hi)))).cover _ hj.1 hji
  rw [hval]
  exact ho.system.transitive _ (j,0) ht (hj.2 n le_rfl)

/-- One observing club for every late row. For each row the finite
palette is fixed before a source or a further observer club is specified. -/
theorem RecurrentPrefixTower.observer_family (h : RecurrentPrefixTower k μ G E Q T V b)
    {f r : ℕ → ℕ} (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hR : ReceiverData k μ C D G P r f) (hq : Q ⊆ E) (he : E ⊆ D)
    (hA : PcfProject.Stationary A) (ha : TowerAddresses k b T A id) :
    ∃ S ⊆ A, ∃ d L, SelfRowCap k μ G S d ∧ IsClub L ∧
      ∀ n > d, ObservedColumn k μ G S (terminalFloor k G E n) d n ∧
        S ⊆ terminalFloor k G E n ∧ ObservedSchedule k S (terminalFloor k G E n) L n := by
  obtain ⟨S,hs,d,ho⟩ := h.self_cap hd hu hR hq he hA ha
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have aux (n : ℕ) : ∃ L : Set (Point δ), IsClub L ∧
      (d < n → ObservedSchedule k S (terminalFloor k G E n) L n) := by
    by_cases hn : d < n
    · obtain ⟨col,hsub⟩ := h.observed hR hq he ha hs ho hn
      have hx : IsCofinal (terminalFloor k G E n) :=
        stationary_isCofinal (stationary_mono hsub ho.plateau.stationary)
      obtain ⟨L,hL⟩ := col.schedule hd hu hk hp hg hc hx
      exact ⟨L,hL.club,fun _ => hL⟩
    exact ⟨univ,IsClub.univ,fun he => (hn he).elim⟩
  choose L hL hl using aux
  have hi : IsClub (⋂ n, L n) := IsClub.iInter hcf hω hL
  refine ⟨S,hs,d,_,ho,hi,fun n hn => ?_⟩
  obtain ⟨col,hsub⟩ := h.observed hR hq he ha hs ho hn
  exact ⟨col,hsub,(hl n hn).thin (iInter_subset _ n) hi⟩

end InfinitaryCombinatorics.PCF

/-!
# One threshold for every eligible late finite input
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
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
/-- A single station threshold works simultaneously at all late
heights, with a choice from the previously fixed finite set.
The threshold may depend on the further club L. -/
theorem simultaneous_observed_capture
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (ho : SelfRowCap k μ G S d)
    (h : ∀ n > d, ObservedColumn k μ G S (terminalFloor k G E n) d n)
    {L : Set (Point δ)} (hL : IsClub L) :
    ∃ t, ∀ n > d, ∀ j ∈ terminalFloor k G E n, t < j →
      CapturedByPeak k G (S ∩ L) (observedPalette k S (terminalFloor k G E n) n) n j := by
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have aux (n : ℕ) : ∃ t, d < n → ∀ j ∈ terminalFloor k G E n, t < j →
      CapturedByPeak k G (S ∩ L) (observedPalette k S (terminalFloor k G E n) n) n j := by
    by_cases hn : d < n
    · obtain ⟨t,ht⟩ := (h n hn).capture hd hu hk hp hg hc hL
      exact ⟨t,fun _ => ht⟩
    exact ⟨Classical.arbitrary _,fun he => (hn he).elim⟩
  choose t ht using aux
  have hi : IsClub (⋂ n, Ici (t n)) := IsClub.iInter hcf hω (fun _ => PcfProject.isClub_Ici _)
  obtain ⟨l,_,hl⟩ := stationary_meets_club ho.plateau.stationary hi
  exact ⟨l,fun n hn j hj hjl => ht n hn j hj
    ((show t n ≤ l from mem_iInter.mp hl n).trans_lt hjl)⟩

end InfinitaryCombinatorics.PCF
