import InfinitaryCombinatorics.PCF.Sh805.ObserverEnvelopeTower

/-!
# The first observer colour available to an actual input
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
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
  {q r₀ : ℕ} {B B' : Set (Point δ)}
/-- A gate is above the original input station. It need not be the
first station of its colour witnessing generator membership. -/
def observerGate (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (H : Set (Point δ)) (n m : ℕ) (j : Point δ) :=
  ∃ l ∈ H, j < l ∧ (j,n+1) ∈ G (finStep (k l) (m+1))

def observerCell (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (E S H : Set (Point δ)) (n m : ℕ) : Set (Point δ) :=
  {j ∈ terminalFloor k G E n | observerGate k G H n m j ∧
    ∀ q ∈ observedHeights k G E S n, observerGate k G H n q j → m ≤ q}

theorem ObserverAtlas.cover_cells (h : ObserverAtlas k μ G E S H d) :
    ∃ t, ∀ n > d, ∀ j ∈ terminalFloor k G E n, t < j →
      ∃ m ∈ observedHeights k G E S n, j ∈ observerCell k G E S H n m := by
  classical
  obtain ⟨t,ht⟩ := h.capture
  refine ⟨t,?_⟩
  intro n hn j hj htj
  have he : ∃ m, m ∈ observedHeights k G E S n ∧ observerGate k G H n m j :=
    ht n hn j hj htj
  exact ⟨_,(Nat.find_spec he).1,hj,(Nat.find_spec he).2,
    fun _ hq hg => Nat.find_min' he ⟨hq,hg⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# An intrinsic finite partition of the eligible row after a bounded part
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
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
  {q r₀ : ℕ} {B B' : Set (Point δ)}
theorem observerCell_unique (hm : m ∈ observedHeights k G E S n)
    (hq : q ∈ observedHeights k G E S n)
    (hj : j ∈ observerCell k G E S H n m) (hj' : j ∈ observerCell k G E S H n q) :
    m = q :=
  le_antisymm (hj.2.2 q hq hj'.2.1) (hj'.2.2 m hm hj.2.1)

theorem observerCell_disjoint (hm : m ∈ observedHeights k G E S n)
    (hq : q ∈ observedHeights k G E S n) (hne : m ≠ q) (H : Set (Point δ)) :
    Disjoint (observerCell k G E S H n m) (observerCell k G E S H n q) :=
  Set.disjoint_left.mpr fun _ hj hj' => hne (observerCell_unique hm hq hj hj')

/-- A common cut has closed all the countably many gates, including
gates in non-minimal colours. -/
def GatesBelow (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (H : Set (Point δ)) (i : Point δ) : Prop :=
  ∀ n m : ℕ, ∀ j < i, observerGate k G H n m j →
    ∃ l ∈ H, l < i ∧ (j,n+1) ∈ G (finStep (k l) (m+1))

end InfinitaryCombinatorics.PCF

/-!
# Closing every gate on a common club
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
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
  {q r₀ : ℕ} {B B' : Set (Point δ)}
theorem gatesBelow_club (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (H : Set (Point δ)) (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    ∃ M : Set (Point δ), IsClub M ∧ ∀ i ∈ M, GatesBelow k G H i := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have aux (n m : ℕ) (j : Point δ) : ∃ l, observerGate k G H n m j →
      l ∈ H ∧ (j,n+1) ∈ G (finStep (k l) (m+1)) := by
    by_cases hg : observerGate k G H n m j
    · obtain ⟨l,hl,_,hmem⟩ := hg
      exact ⟨l,fun _ => ⟨hl,hmem⟩⟩
    exact ⟨j,fun h' => (hg h').elim⟩
  choose f hf using aux
  choose L hL hh using fun n m => club_closed_below hd hu (f n m)
  refine ⟨_,IsClub.iInter hcf hω (fun n => IsClub.iInter hcf hω (hL n)),?_⟩
  intro i hi n m j hji hj
  have hl := hf n m j hj
  exact ⟨_,hl.1,hh n m i (mem_iInter.mp (mem_iInter.mp hi n) m) j hji,hl.2⟩

theorem ObserverAtlas.at_gate (h : ObserverAtlas k μ G E S H d)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hi : i ∈ H) (hg : GatesBelow k G H i)
    (hj : observerGate k G H n m j) (hji : j < i) :
    (j,n+1) ∈ G (finStep (k i) (m+1)) := by
  obtain ⟨l,hl,hli,he⟩ := hg n m j hji hj
  exact h.observer.system.transitive _ (l,m+1) (h.nested n hn m hm i hi l hl hli) he

end InfinitaryCombinatorics.PCF

/-!
# Force a prescribed observer response onto its own disjoint cell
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
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
  {q r₀ : ℕ} {B B' : Set (Point δ)}
theorem ObserverAtlas.avoid_lower (h : ObserverAtlas k μ G E S H d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hi : i ∈ H) (hg : GatesBelow k G H i)
    (hU : CutLaw (terminalFloor k G E n) i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length (finStep (k i) (m+1))))
    (hq : q ∈ observedHeights k G E S n) (hlt : q < m) :
    U.Eventually fun j => ¬ observerGate k G H n q j := by
  rcases hU.ultra.eventually_or_eventually_not (observerGate k G H n q) with he | he
  · have hle := pairedRow_le_of_generator hk hp h.observer.system hU.ultra ht
      (U.eventually_mono (U.eventually_and he hU.sites)
        fun _ hj => h.at_gate hn hq hi hg hj.1 hj.2.2)
    exact ((finStep_strictMono _ (Nat.succ_lt_succ hlt)).not_ge hle).elim
  exact he

/-- Every tail law realizing m, not just some choice of witness, uses
the m-cell. A smaller gate would put it in a lower generator. -/
theorem ObserverAtlas.concentrate (h : ObserverAtlas k μ G E S H d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hi : i ∈ H) (hg : GatesBelow k G H i)
    (hU : CutLaw (terminalFloor k G E n) i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length (finStep (k i) (m+1)))) :
    CutLaw (observerCell k G E S H n m) i U := by
  have avoid (a : ℕ) : U.Eventually fun j => ∀ q < a, q < m →
      q ∈ observedHeights k G E S n → ¬ observerGate k G H n q j := by
    induction a with
    | zero => exact U.eventually_of_forall fun _ _ hq => (Nat.not_lt_zero _ hq).elim
    | succ a ih =>
      have aux : U.Eventually fun j => a < m → a ∈ observedHeights k G E S n →
          ¬ observerGate k G H n a j := by
        by_cases hx : a < m ∧ a ∈ observedHeights k G E S n
        · exact U.eventually_mono (h.avoid_lower hk hp hn hi hg hU ht hx.2 hx.1) fun _ hh _ _ => hh
        exact U.eventually_of_forall fun _ ha he => (hx ⟨ha,he⟩).elim
      refine U.eventually_mono (U.eventually_and ih aux) ?_
      intro j hj q hq
      rcases (Nat.le_of_lt_succ hq).eq_or_lt with rfl|hlt
      · exact hj.2
      exact hj.1 q hlt
  have he := pairedRow_generator hk hp h.observer.system hU.ultra ht
  refine ⟨hU.ultra,U.eventually_mono (U.eventually_and hU.sites (U.eventually_and he (avoid m))) ?_,
    hU.finalSeg⟩
  intro j hj
  exact ⟨⟨hj.1.1,⟨i,hi,hj.1.2,hj.2.1⟩,fun q hq hgate =>
    le_of_not_gt fun hlt => hj.2.2 q hlt hlt hq hgate⟩,hj.1.2⟩

end InfinitaryCombinatorics.PCF

/-!
# Realize and detect the cell colour on the observer core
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
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
  {q r₀ : ℕ} {B B' : Set (Point δ)}
theorem ObserverAtlas.colour_at (h : ObserverAtlas k μ G E S H d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hi : i ∈ H) (hg : GatesBelow k G H i) :
    TailRowLevel k (observerCell k G E S H n m) i n m := by
  obtain ⟨U,hU,ht⟩ := h.read n hn m hm i hi
  exact ⟨U,h.concentrate hk hp hn hi hg hU ht,ht⟩

theorem ObserverAtlas.detect (h : ObserverAtlas k μ G E S H d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hq : q ∈ observedHeights k G E S n)
    (hi : i ∈ H) (hg : GatesBelow k G H i)
    (hw : TailRowLevel k (observerCell k G E S H n m) i n q) : m = q := by
  obtain ⟨U,hU,ht⟩ := hw
  have hv := h.concentrate hk hp hn hi hg (hU.enlarge (fun _ hj => hj.1)) ht
  by_contra hne
  exact hU.ultra.1.not_eventually_of_forall_not
    (fun _ hj => hne (observerCell_unique hm hq hj.1.1 hj.2.1))
    (U.eventually_and hU.sites hv.sites)

end InfinitaryCombinatorics.PCF

/-!
# Read out the maximum of the individual cell at every closed cut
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
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
  {q r₀ : ℕ} {B B' : Set (Point δ)}
/-- A maximum on a complete cell prefix, with cofinal attainment. -/
structure CellMaximum (k : Point δ → Cardinal.{u}) (X : Set (Point δ))
    (n : ℕ) (i : Point δ) (ν : Cardinal.{u}) : Prop where
  tail : ∃ W, CutLaw X i W ∧
    HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length ν)
  maximum : ∀ ξ, OnSupport (pairedRow k (fun _ => n)) (X ∩ Iio i) ξ → ξ ≤ ν

theorem ObserverAtlas.cell_maximum (h : ObserverAtlas k μ G E S H d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hi : i ∈ H) (hg : GatesBelow k G H i) :
    CellMaximum k (observerCell k G E S H n m) n i (finStep (k i) (m+1)) := by
  refine ⟨h.colour_at hk hp hn hm hi hg,?_⟩
  rintro ξ ⟨J,hJ,hns,ht⟩
  have he : J.Eventually (· ∈ (observerCell k G E S H n m ∩ Iio i : Set (Point δ))) :=
    (hJ.small_or_compl_small _).resolve_left hns
  exact pairedRow_le_of_generator hk hp h.observer.system hJ ht
    (J.eventually_mono he fun _ hj => h.at_gate hn hm hi hg hj.1.2.1 hj.2)

theorem ObserverAtlas.cell_cofinal (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n) :
    IsCofinal (observerCell k G E S H n m) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨M,hM,hg⟩ := gatesBelow_club k G H hd hu
  intro j
  obtain ⟨l,hjl⟩ := exists_gt j
  obtain ⟨i,⟨hi,hiM⟩,hli⟩ := stationary_isCofinal (stationary_inter_isClub hcf h.stationary hM) l
  obtain ⟨U,hU,_⟩ := h.colour_at hk hp hn hm hi (hg i hiM)
  by_contra hneg
  exact hU.ultra.1.not_eventually_of_forall_not
    (fun a ha => hneg ⟨a,ha.1.1,ha.2.le⟩) (U.eventually_and hU.sites (hU.finalSeg j (hjl.trans_le hli)))

end InfinitaryCombinatorics.PCF

/-!
# Every cofinal refinement of a cell has the same response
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
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
  {q r₀ : ℕ} {B B' : Set (Point δ)}
/-- The club witnessing persistence may depend on the actual
refinement. Nothing is assumed about its cardinality of choices. -/
theorem ObserverAtlas.persistent (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hy : Y ⊆ observerCell k G E S H n m) (hY : IsCofinal Y) :
    ObservedPeak k S Y n m := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨M,hM,hg'⟩ := gatesBelow_club k G H hd hu
  have hs : Y ⊆ terminalFloor k G E n := fun _ hj => (hy hj).1
  obtain ⟨q,hq⟩ := ((h.source n hn).restrict hs).peak hd hu hk hp hg hc hY
  have hmem : q ∈ observedHeights k G E S n := ⟨Y,hs,hY,hq⟩
  obtain ⟨L,hL,hpeak⟩ := hq.2
  obtain ⟨i,hi,hiM,hiL⟩ := stationary_meets_club h.stationary (hM.inter hcf hL)
  have he := h.detect hk hp hn hm hmem hi (hg' i hiM)
    ((hpeak i ⟨h.sub hi,hiL⟩).1.mono hy)
  exact he.symm ▸ hq

end InfinitaryCombinatorics.PCF

/-!
# At external cuts every individual response is a genuine maximum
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
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
  {q r₀ : ℕ} {B B' : Set (Point δ)}
/-- This is for each individual colour, not just the one maximizing
the external value. No monotonicity of external responses is used. -/
theorem ObserverCut.cell_maximum (h : ObserverCut k μ G E S H d t i τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hM : ∀ l ∈ M, GatesBelow k G H l) (hi : i ∈ M)
    (hU : CutLaw (H ∩ M) i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length ν)) :
    CellMaximum k (observerCell k G E S H n m) n i ν := by
  have he (l) (hl : l ∈ H ∩ M) := h.atlas.colour_at hk hp hn hm hl.1 (hM l hl.2)
  refine ⟨hU.substitute_height hk hp he ht,?_⟩
  rintro ξ ⟨J,hJ,hns,hξ⟩
  have hj : J.Eventually (· ∈ (observerCell k G E S H n m ∩ Iio i : Set (Point δ))) :=
    (hJ.small_or_compl_small _).resolve_left hns
  refine pairedRow_le_of_generator hk hp h.atlas.observer.system hJ hξ (J.eventually_mono hj ?_)
  intro j hj'
  obtain ⟨l,hl,hli,hmem⟩ := hM i hi n m j hj'.2 hj'.1.2.1
  exact h.absorb hk hp hn hm (hU.enlarge inter_subset_left) ht hl hli hmem

end InfinitaryCombinatorics.PCF

/-!
# A persistent finite partition independent of the external cut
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
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
  {q r₀ : ℕ} {B B' : Set (Point δ)}
/-- The cells themselves do not depend on a cut, a law, or a further
refinement. The persistence statement is for each cofinal subset,
not a common club for arbitrarily many subsets. -/
theorem ObserverAtlas.partition (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) :
    ∃ t M, IsClub M ∧ PcfProject.Stationary (H ∩ M) ∧
      ∀ n > d, (observedHeights k G E S n).Finite ∧
        (∀ j ∈ terminalFloor k G E n, t < j →
          ∃! m, m ∈ observedHeights k G E S n ∧ j ∈ observerCell k G E S H n m) ∧
        ∀ m ∈ observedHeights k G E S n, IsCofinal (observerCell k G E S H n m) ∧
          (∀ Y ⊆ observerCell k G E S H n m, IsCofinal Y → ObservedPeak k S Y n m) ∧
          (∀ l ∈ H ∩ M, CellMaximum k (observerCell k G E S H n m) n l
            (finStep (k l) (m+1))) ∧
          ∀ t' i τ, ObserverCut k μ G E S H d t' i τ → i ∈ M →
            ∀ U, CutLaw (H ∩ M) i U → ∀ ν,
              HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length ν) →
              CellMaximum k (observerCell k G E S H n m) n i ν := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨M,hM,hm⟩ := gatesBelow_club k G H hd hu
  obtain ⟨t,ht⟩ := h.cover_cells
  refine ⟨t,M,hM,stationary_inter_isClub hcf h.stationary hM,?_⟩
  intro n hn
  refine ⟨h.finite n hn,?_,?_⟩
  · intro j hj htj
    obtain ⟨m,hp',hj'⟩ := ht n hn j hj htj
    exact ⟨m,⟨hp',hj'⟩,fun _ hh => observerCell_unique hh.1 hp' hh.2 hj'⟩
  intro m hm'
  exact ⟨h.cell_cofinal hd hu hk hp hn hm',
    fun _ hy hY => h.persistent hd hu hk hp hg hc hn hm' hy hY,
    fun l hl => h.cell_maximum hk hp hn hm' hl.1 (hm l hl.2),
    fun _ _ _ hx hi _ hU _ hv => hx.cell_maximum hk hp hn hm' hm hi hU hv⟩

end InfinitaryCombinatorics.PCF
