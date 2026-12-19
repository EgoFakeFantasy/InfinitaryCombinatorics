import InfinitaryCombinatorics.PCF.Sh805.PeakMeshExtension
import InfinitaryCombinatorics.PCF.Sh805.PersistentObserverPartition

/-!
# Lift a cofinal raw generator trace to a complete observer colour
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
  {ρ ξ : Cardinal.{u}} {γ : ℕ → Cardinal.{u}}
theorem ObserverAtlas.lift_support (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hy : ObservedPeak k S Y n m) (he : ∀ j ∈ Y, (j,n+1) ∈ G ν) :
    ∀ l ∈ H, (l,m+1) ∈ G ν := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  have hG := h.observer.system
  obtain ⟨M,hM,hpeak⟩ := hy.2
  intro l hl
  obtain ⟨l',hll'⟩ := exists_gt l
  obtain ⟨i,⟨hi,hiM⟩,hli⟩ := stationary_isCofinal (stationary_inter_isClub hcf h.stationary hM) l'
  obtain ⟨U,hU,ht⟩ := (hpeak i ⟨h.sub hi,hiM⟩).1
  have hg : U.Eventually fun j => (j,n+1) ∈ G ν :=
    U.eventually_mono hU.sites (fun j hj => he j hj.1)
  have hv : (i,m+1) ∈ pcfClosure (rowArray k) (G ν) := by
    have hu' := hU.ultra.pushforward (fun j => (j,n+1))
    exact ⟨_,hu',fun hs => (hu'.small_iff_not_eventually _).mp hs hg,
      (raw_height_iff hk hp hU.ultra (fun _ => n) _).mpr ht⟩
  exact hG.transitive ν (i,m+1) ((hG.closed _).subset hv)
    (h.nested n hn m hm _ hi l hl (hll'.trans_le hli))

end InfinitaryCombinatorics.PCF

/-!
# An arbitrary generator sees a cofinal part of the cell iff it contains the whole observer colour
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
  {ρ ξ : Cardinal.{u}} {γ : ℕ → Cardinal.{u}}
theorem ObserverAtlas.cell_saturation (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n) :
    IsCofinal {j ∈ observerCell k G E S H n m | (j,n+1) ∈ G ν} ↔
      ∀ l ∈ H, (l,m+1) ∈ G ν := by
  constructor
  · intro hy
    exact h.lift_support hd hu hk hp hn hm
      (h.persistent (Y := {j ∈ observerCell k G E S H n m | (j,n+1) ∈ G ν})
        hd hu hk hp hg hc hn hm (fun _ hj => hj.1) hy) (fun _ hj => hj.2)
  intro he t
  obtain ⟨j,hj,ht⟩ := h.cell_cofinal hd hu hk hp hn hm t
  obtain ⟨l,hl,_,hgate⟩ := hj.2.1
  exact ⟨j,⟨hj,h.observer.system.transitive _ (l,m+1) (he l hl) hgate⟩,ht⟩

/-- No top generator can cut a single cell into two cofinal parts. -/
theorem ObserverAtlas.cell_total (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hy : IsCofinal {j ∈ observerCell k G E S H n m | (j,n+1) ∈ G ν}) :
    ∀ j ∈ observerCell k G E S H n m, (j,n+1) ∈ G ν := by
  have hrow := (h.cell_saturation hd hu hk hp hg hc hn hm).mp hy
  intro j hj
  obtain ⟨l,hl,_,hgate⟩ := hj.2.1
  exact h.observer.system.transitive _ (l,m+1) (hrow l hl) hgate

end InfinitaryCombinatorics.PCF

/-!
# Cofinal hits in an eligible column force an observer response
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
  {ρ ξ : Cardinal.{u}} {γ : ℕ → Cardinal.{u}}
theorem ObserverAtlas.cofinal_hit (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hn : d < n)
    (hy : IsCofinal {j ∈ terminalFloor k G E n | (j,n+1) ∈ G ν}) :
    ∃ m ≥ n, ∀ l ∈ H, (l,m+1) ∈ G ν := by
  let Y := {j ∈ terminalFloor k G E n | (j,n+1) ∈ G ν}
  have hs : Y ⊆ terminalFloor k G E n := fun _ hj => hj.1
  obtain ⟨m,hm⟩ := ((h.source n hn).restrict hs).peak hd hu hk hp hg hc hy
  exact ⟨m,hm.1,h.lift_support hd hu hk hp hn ⟨Y,hs,hy,hm⟩ hm (fun _ hj => hj.2)⟩

theorem ObserverAtlas.missed_column (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hi : i ∈ H) (hmiss : (i,0) ∉ G ν) :
    ∃ a : ℕ, ∀ n ≥ a, ¬ IsCofinal {j ∈ terminalFloor k G E n | (j,n+1) ∈ G ν} := by
  obtain ⟨b,hb⟩ := missing_pure_tail hk hw h.observer.system hmiss
  refine ⟨max (d+1) b,?_⟩
  intro n hn hcof
  obtain ⟨m,hm,he⟩ := h.cofinal_hit hd hu hk hp hg hc
    (Nat.lt_of_succ_le ((le_max_left _ _).trans hn)) hcof
  exact hb m (((le_max_right _ _).trans hn).trans hm) (he i hi)

end InfinitaryCombinatorics.PCF

/-!
# A uniform last hit for every generator missing an observer terminal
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
  {ρ ξ : Cardinal.{u}} {γ : ℕ → Cardinal.{u}}
/-- The use of uncountable cofinality is at the top of the original
diagram. Countable local cuts are not subsumed. -/
theorem ObserverAtlas.missed_tail (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hi : i ∈ H) (hmiss : (i,0) ∉ G ν) :
    ∃ t a, ∀ n ≥ a, ∀ j ∈ terminalFloor k G E n, t < j → (j,n+1) ∉ G ν := by
  obtain ⟨a,ha⟩ := h.missed_column hd hu hk hp hg hc hw hi hmiss
  have aux (n : ℕ) : ∃ t, a ≤ n → ∀ j ∈ terminalFloor k G E n, t < j → (j,n+1) ∉ G ν := by
    by_cases hn : a ≤ n
    · obtain ⟨t,ht⟩ := BddAbove.of_not_isCofinal (ha n hn)
      exact ⟨t,fun _ j hj htl hmem => htl.not_ge (ht (show j ∈
        {j ∈ terminalFloor k G E n | (j,n+1) ∈ G ν} from ⟨hj,hmem⟩))⟩
    exact ⟨i,fun h' => (hn h').elim⟩
  choose t ht using aux
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have hcl : IsClub (⋂ n, Ici (t n)) := IsClub.iInter hcf hω (fun _ => PcfProject.isClub_Ici _)
  obtain ⟨l,_,hl⟩ := stationary_meets_club h.stationary hcl
  exact ⟨l,a,fun n hn j hj hlj => ht n hn j hj
    ((show t n ≤ l from mem_iInter.mp hl n).trans_lt hlj)⟩

end InfinitaryCombinatorics.PCF

/-!
# Pass to and from the true terminal coordinate on every original site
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
  {ρ ξ : Cardinal.{u}} {γ : ℕ → Cardinal.{u}}
theorem eligible_entry (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hs : JechSystem (rowArray k) G) (hj : j ∈ E) :
    ∃ a : ℕ, ∀ n ≥ a, j ∈ terminalFloor k G E n := by
  obtain ⟨a,ha⟩ := omegaStep_tail (hk j) (rowArray_regular hk) (rowArray_progressive hk hp)
    (hw j) (r := fun n => (j,n+1)) (fun _ => rfl) (hs.generates _)
  exact ⟨a,fun _ hn => ⟨hj,fun m hm => ha m (hn.trans hm)⟩⟩

theorem ObserverAtlas.hit_tail (h : ObserverAtlas k μ G E S H d)
    (he : ∀ l ∈ H, (l,0) ∈ G ν) :
    ∃ t, ∀ n > d, ∀ j ∈ terminalFloor k G E n, t < j → (j,n+1) ∈ G ν := by
  obtain ⟨t,ht⟩ := h.capture
  refine ⟨t,?_⟩
  intro n hn j hj htj
  obtain ⟨m,hm,l,hl,_,hmem⟩ := ht n hn j hj htj
  have hs := h.observer.system
  have hhi := h.observer.plateau.tail l (h.sub hl) m
    (hn.le.trans (h.lower n hn m hm))
  exact hs.transitive _ (l,m+1) (hs.transitive _ (l,0) (he l hl) hhi) hmem

theorem ObserverAtlas.hit_terminal (h : ObserverAtlas k μ G E S H d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (he : ∀ l ∈ H, (l,0) ∈ G ν) :
    ∃ t, ∀ j ∈ E, t < j → (j,0) ∈ G ν := by
  obtain ⟨t,ht⟩ := h.hit_tail he
  refine ⟨t,?_⟩
  intro j hj htj
  by_contra hn
  obtain ⟨a,ha⟩ := missing_pure_tail hk hw h.observer.system hn
  obtain ⟨b,hb⟩ := eligible_entry hk hp hw h.observer.system hj
  let n := max (d+1) (max a b)
  exact ha n ((le_max_left _ _).trans (le_max_right _ _))
    (ht n (Nat.lt_of_succ_le (le_max_left _ _)) j
      (hb n ((le_max_right _ _).trans (le_max_right _ _))) htj)

end InfinitaryCombinatorics.PCF

/-!
# The cofinal observer test is total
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
  {ρ ξ : Cardinal.{u}} {γ : ℕ → Cardinal.{u}}
theorem ObserverAtlas.missed_terminal (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hi : i ∈ H) (hmiss : (i,0) ∉ G ν) :
    ∃ t, ∀ j ∈ E, t < j → (j,0) ∉ G ν := by
  obtain ⟨t,a,ha⟩ := h.missed_tail hd hu hk hp hg hc hw hi hmiss
  refine ⟨t,?_⟩
  intro j hj htj he
  obtain ⟨b,hb⟩ := eligible_entry hk hp hw h.observer.system hj
  have hx := hb (max a b) (le_max_right _ _)
  exact ha _ (le_max_left _ _) j hx htj
    (h.observer.system.transitive _ (j,0) he (hx.2 _ le_rfl))

theorem ObserverAtlas.cofinal_iff (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hsub : H ⊆ E) :
    IsCofinal {j ∈ E | (j,0) ∈ G ν} ↔ ∀ i ∈ H, (i,0) ∈ G ν := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  constructor
  · intro he i hi
    by_contra ha
    obtain ⟨t,ht⟩ := h.missed_terminal hd hu hk hp hg hc hw hi ha
    obtain ⟨l,htl⟩ := exists_gt t
    obtain ⟨j,hj,hlj⟩ := he l
    exact ht j hj.1 (htl.trans_le hlj) hj.2
  intro hx t
  obtain ⟨j,hj,ht⟩ := stationary_isCofinal h.stationary t
  exact ⟨j,⟨hsub hj,hx j hj⟩,ht⟩

end InfinitaryCombinatorics.PCF

/-!
# A unique terminal generator threshold at the uncountable top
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
  {ρ ξ : Cardinal.{u}} {γ : ℕ → Cardinal.{u}}
/-- No restriction to labels below μ. The top threshold must not be
confused with a deficient prefix value. -/
structure ObserverValue (G : Cardinal.{u} → Set (Point δ × ℕ)) (H : Set (Point δ))
    (τ : Cardinal.{u}) : Prop where
  regular : τ.IsRegular
  accept : ∀ l ∈ H, (l,0) ∈ G τ
  reject : ∀ ν < τ, ∃ l ∈ H, (l,0) ∉ G ν

theorem ObserverValue.unique (h : ObserverValue G H τ) (h' : ObserverValue G H ν) :
    τ = ν := by
  rcases lt_trichotomy τ ν with he|he|he
  · obtain ⟨j,hj,hj'⟩ := h'.reject τ he
    exact (hj' (h.accept j hj)).elim
  · exact he
  obtain ⟨j,hj,hj'⟩ := h.reject ν he
  exact (hj' (h'.accept j hj)).elim

theorem ObserverValue.above (h : ObserverValue G H τ)
    (ha : ObserverAtlas k μ G E S H d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hg : StrictMono k)
    (hs : μ.IsSingular) (hco : ∀ ξ < μ, ∃ i, ξ < k i) : μ < τ := by
  refine lt_of_le_of_ne (le_of_not_gt ?_) (fun he => hs.2 (he.symm ▸ h.regular).cof_ord)
  intro hlt
  obtain ⟨i,hi⟩ := hco _ hlt
  obtain ⟨j,hj,hij⟩ := stationary_isCofinal ha.stationary i
  have hv : horizontalRow k 0 j ≤ τ :=
    (ha.observer.system.generates τ).le (rowArray_regular hk) (h.accept j hj)
  exact ((hi.trans_le (hg.monotone hij)).trans (base_lt_horizontalRow k 0 j)).not_ge hv

end InfinitaryCombinatorics.PCF

/-!
# Recover the top threshold from a genuine end law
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
  {ρ ξ : Cardinal.{u}} {γ : ℕ → Cardinal.{u}}
/-- The ideal of sets bounded on X. No closedness of X is imposed. -/
def observerEnd (X : Set (Point δ)) [Nonempty (Point δ)] : Ideal (Point δ) where
  Small P := ∃ t, ∀ j ∈ X, t < j → ¬ P j
  empty_small := ⟨Classical.arbitrary _,fun _ _ _ h => h⟩
  subset_small := by
    rintro _ _ ⟨t,h⟩ hs
    exact ⟨t,fun j hj hl hm => h j hj hl (hs _ hm)⟩
  union_small := by
    rintro _ _ ⟨t,h⟩ ⟨s,h'⟩
    refine ⟨max t s,?_⟩
    rintro j hj hm (ha|hb)
    · exact h j hj ((le_max_left _ _).trans_lt hm) ha
    exact h' j hj ((le_max_right _ _).trans_lt hm) hb

theorem observerEnd.proper [Nonempty (Point δ)] [NoMaxOrder (Point δ)] (hx : IsCofinal X) :
    (observerEnd X).IsProper := by
  rintro ⟨t,ht⟩
  obtain ⟨l,hl⟩ := exists_gt t
  obtain ⟨j,hj,hjl⟩ := hx l
  exact ht j hj (hl.trans_le hjl) trivial

theorem ObserverAtlas.top_value (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) :
    ∃ τ, ObserverValue G H τ := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨U,hU,hl⟩ := exists_ultrafilterDual_ideal_extending _
    (observerEnd.proper (stationary_isCofinal h.stationary))
  have hs : U.Eventually (· ∈ H) :=
    hl _ ⟨Classical.arbitrary _,fun _ hj _ hn => hn hj⟩
  have he (l : Point δ) : U.Eventually fun j => l < j :=
    hl _ ⟨l,fun _ _ hj hn => hn hj⟩
  obtain ⟨τ,hτ,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) hU
  have ha := h.observer.system.readout_iff (rowArray_regular hk)
    (rowArray_progressive hk hp) (PeakReadings.point_size hk hp) hU.1 (fun j => (j,0)) |>.mp ht
  refine ⟨τ,hτ,?_,?_⟩
  · intro l hL
    by_contra hn
    exact hU.1.not_eventually_of_forall_not (fun j hj =>
      hn (h.observer.system.transitive _ (j,0) hj.2.2
        (h.observer.cover j (h.sub hj.1) l (h.sub hL) hj.2.1)))
      (U.eventually_and hs (U.eventually_and (he l) ha.1))
  intro ν hν
  by_contra hn
  exact hU.1.not_eventually_of_forall_not (fun j hj => hn ⟨j,hj.1,hj.2⟩)
    (U.eventually_and hs (ha.2 ν hν))

end InfinitaryCombinatorics.PCF

/-!
# True cofinality for all prescribed eligible laws on the original domain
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
  {ρ ξ : Cardinal.{u}} {γ : ℕ → Cardinal.{u}}
theorem ObserverAtlas.top_terminal (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (ht : ObserverValue G H τ) (hs : ∀ y, #I < rowArray k y)
    (hK : K.IsProper) (he : K.Eventually fun t => e t ∈ E)
    (hco : ∀ j, K.Eventually fun t => j < e t) :
    HasTrueCofinality (frame (fun t => horizontalRow k 0 (e t)) K) (length τ) := by
  refine h.observer.system.sandwich_readout (rowArray_regular hk)
    (rowArray_progressive hk hp) hs hK (fun t => (e t,0)) ?_ ?_
  · obtain ⟨j,hj⟩ := h.hit_terminal hk hp hw ht.accept
    exact K.eventually_mono (K.eventually_and he (hco j)) fun _ hh => hj _ hh.1 hh.2
  intro ν hν
  obtain ⟨l,hl,hmiss⟩ := ht.reject ν hν
  obtain ⟨j,hj⟩ := h.missed_terminal hd hu hk hp hg hc hw hl hmiss
  exact K.eventually_mono (K.eventually_and he (hco j)) fun _ hh => hj _ hh.1 hh.2

/-- No ultrafilter, Fubini or graph selector assumption on the given
proper ideal. The original eligibility condition is kept explicitly. -/
theorem ObserverAtlas.top_raw (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (ht : ObserverValue G H τ) (hs : ∀ y, #I < rowArray k y)
    (hK : K.IsProper) (he : K.Eventually fun t => e t ∈ terminalFloor k G E (d' t))
    (hco : ∀ j, K.Eventually fun t => j < e t) (hd' : HeightDiverges K d') :
    HasTrueCofinality (frame (fun t => finStep (k (e t)) (d' t+1)) K) (length τ) := by
  refine h.observer.system.sandwich_readout (rowArray_regular hk)
    (rowArray_progressive hk hp) hs hK (fun t => (e t,d' t+1)) ?_ ?_
  · obtain ⟨j,hj⟩ := h.hit_tail ht.accept
    exact K.eventually_mono (K.eventually_and he (K.eventually_and (hco j) (hd' d)))
      fun _ hh => hj _ hh.2.2 _ hh.1 hh.2.1
  intro ν hν
  obtain ⟨l,hl,hmiss⟩ := ht.reject ν hν
  obtain ⟨j,a,hj⟩ := h.missed_tail hd hu hk hp hg hc hw hl hmiss
  exact K.eventually_mono (K.eventually_and he (K.eventually_and (hco j) (hd' a)))
    fun _ hh => hj _ hh.2.2.le _ hh.1 hh.2.1

end InfinitaryCombinatorics.PCF

/-!
# A single true value above μ, including the original terminal product modulo bounded sets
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
  {ρ ξ : Cardinal.{u}} {γ : ℕ → Cardinal.{u}}
/-- The same top value works for the original terminal product on E
and *every* eligible diverging raw array. This says nothing about
a cut of countable cofinality inside the diagram. -/
theorem ObserverAtlas.eligible_top (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hm : μ.IsSingular) (hco : ∀ ξ < μ, ∃ i, ξ < k i) (he : IsCofinal E) :
    letI := point_nonempty hd
    ∃ τ > μ, ObserverValue G H τ ∧
      HasTrueCofinality (frame (horizontalRow k 0) (observerEnd E)) (length τ) ∧
      ∀ (I : Type u) (K : Ideal I) (e : I → Point δ) (v : I → ℕ),
        (∀ y, #I < rowArray k y) → K.IsProper →
        (K.Eventually fun a => e a ∈ terminalFloor k G E (v a)) →
        (∀ j, K.Eventually fun a => j < e a) → HeightDiverges K v →
        HasTrueCofinality (frame (fun a => finStep (k (e a)) (v a+1)) K) (length τ) ∧
        HasTrueCofinality (frame (fun a => horizontalRow k 0 (e a)) K) (length τ) := by
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have h0 j := (hu.trans (hk j)).le
  have hp j := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨τ,ht⟩ := h.top_value hd h0 hp
  refine ⟨τ,ht.above h h0 hg hm hco,ht,?_,?_⟩
  · refine h.top_terminal (e := id) hd hu h0 hp hg hc hw ht
      (PeakReadings.point_size h0 hp) (observerEnd.proper he) ?_ ?_
    · exact ⟨Classical.arbitrary _,fun _ hj _ hn => hn hj⟩
    exact fun j => ⟨j,fun _ _ hj hn => hn hj⟩
  intro I K e v hs hK hx hci hv
  exact ⟨h.top_raw hd hu h0 hp hg hc hw ht hs hK hx hci hv,
    h.top_terminal hd hu h0 hp hg hc hw ht hs hK
      (K.eventually_mono hx fun _ hj => hj.1) hci⟩

end InfinitaryCombinatorics.PCF
