import InfinitaryCombinatorics.PCF.Sh805.FixedRowRectangle
import InfinitaryCombinatorics.PCF.Sh805.ObservedRowsCapture

/-!
# One observation set supporting every choice from the original response palettes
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
/-- The actual input to column n. All sites of E that have already
entered their own terminal generator for good are retained. -/
def observedHeights (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (E S : Set (Point δ)) (n : ℕ) := observedPalette k S (terminalFloor k G E n) n

/-- H is chosen independently of the future external cut. All allowed
responses at late heights, not only one selection, are nested on H. -/
structure ObserverAtlas (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E S H : Set (Point δ)) (d : ℕ) : Prop where
  observer : SelfRowCap k μ G S d
  sub : H ⊆ S
  stationary : PcfProject.Stationary H
  source : ∀ n > d, ObservedColumn k μ G S (terminalFloor k G E n) d n
  finite : ∀ n > d, (observedHeights k G E S n).Finite
  active : ∀ n > d, (observedHeights k G E S n).Nonempty
  lower : ∀ n > d, ∀ m ∈ observedHeights k G E S n, n ≤ m
  read : ∀ n > d, ∀ m ∈ observedHeights k G E S n, ∀ i ∈ H,
    TailRowLevel k (terminalFloor k G E n) i n m
  nested : ∀ n > d, ∀ m ∈ observedHeights k G E S n, ∀ i ∈ H,
    ∀ j ∈ H, j < i → (j,m+1) ∈ G (finStep (k i) (m+1))
  capture : ∃ t, ∀ n > d, ∀ j ∈ terminalFloor k G E n, t < j →
    CapturedByPeak k G H (observedHeights k G E S n) n j

theorem ObserverAtlas.grid (h : ObserverAtlas k μ G E S H d)
    (hs : ∀ r, p r ∈ observedHeights k G E S (d+r+1)) :
    PeakGeneratorGrid k μ G H p := by
  have hl (r : ℕ) : d < d+r+1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  refine ⟨h.stationary,h.observer.system,?_,?_,?_,?_⟩
  · exact fun r => (Nat.lt_succ_of_le (Nat.le_add_left r d)).trans_le
      (h.lower _ (hl r) _ (hs r))
  · exact fun j hj r => h.observer.plateau.tail j (h.sub hj) _
      ((hl r).le.trans (h.lower _ (hl r) _ (hs r)))
  · exact fun n τ ht ho => h.observer.plateau.rows n τ ht (ho.mono h.sub)
  exact fun i hi j hj hji r => h.nested _ (hl r) _ (hs r) i hi j hj hji

end InfinitaryCombinatorics.PCF

/-!
# Realize the observer atlas from the unshifted tower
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
theorem RecurrentPrefixTower.observer_atlas (h : RecurrentPrefixTower k μ G E Q T V b)
    {f r : ℕ → ℕ} (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hR : ReceiverData k μ C D G P r f) (hq : Q ⊆ E) (he : E ⊆ D)
    (hA : PcfProject.Stationary A) (ha : TowerAddresses k b T A id) :
    ∃ S ⊆ A, ∃ d H, ObserverAtlas k μ G E S H d := by
  letI := point_nonempty hd
  have hk' (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨S,hS,d,L,ho,hL,hc'⟩ := h.observer_family hd hu hk' hp hg hc hR hq he hA ha
  have hsl := stationary_inter_isClub hcf ho.plateau.stationary hL
  obtain ⟨F,hF,hanchor⟩ := row_anchor_club (μ := μ) (k := k) hd hu hk ho.system hsl
    (fun n τ ht hq' => ho.plateau.rows n τ ht (hq'.mono inter_subset_left))
  have hcol := fun n hn => (hc' n hn).1
  refine ⟨S,hS,d,(S ∩ L) ∩ F,ho,fun _ hj => hj.1.1,
    stationary_inter_isClub hcf hsl hF,hcol,fun n hn => (hc' n hn).2.2.finite,
    fun n hn => (hc' n hn).2.2.active,fun n hn => (hc' n hn).2.2.lower,
    fun n hn m hm i hi => (hc' n hn).2.2.read m hm i hi.1,?_,?_⟩
  · intro n hn m hm i hi j hj hji
    obtain ⟨U,hU,ha'⟩ := hanchor i hi.2 j hj hji
    exact ha'.at_value hk' hp ho.system hU.ultra
      ((hc' n hn).2.2.fixed m hm i hi.1 U hU)
      ((finStep_lt_omegaStep _ _).trans ((Order.lt_succ _).trans (ho.below _ hi.1.1)))
  simpa only [inter_assoc,observedHeights] using
    simultaneous_observed_capture hd hu hk' hp hg hc ho hcol (hL.inter hcf hF)

end InfinitaryCombinatorics.PCF

/-!
# Close one club under the actual capturing stations for every input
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
/-- Reduction to an intermediate observer still below the cut. -/
def CapturedInside (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E S H : Set (Point δ))
    (d : ℕ) (t i : Point δ) :=
  ∀ n > d, ∀ j ∈ terminalFloor k G E n, t < j → j < i →
    ∃ m ∈ observedHeights k G E S n, ∃ l ∈ H, l < i ∧
      (j,n+1) ∈ G (finStep (k l) (m+1))

theorem ObserverAtlas.close_captures (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    ∃ t M, IsClub M ∧ ∀ i ∈ M, t < i ∧ i ∈ StrictLimitPoints H ∧
      CapturedInside k G E S H d t i := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  obtain ⟨t,ht⟩ := h.capture
  have aux (n : ℕ) (j : Point δ) : ∃ l, d < n → j ∈ terminalFloor k G E n → t < j →
      l ∈ H ∧ ∃ m ∈ observedHeights k G E S n, (j,n+1) ∈ G (finStep (k l) (m+1)) := by
    by_cases he : d < n ∧ j ∈ terminalFloor k G E n ∧ t < j
    · obtain ⟨m,hm,l,hl,_,ha⟩ := ht n he.1 j he.2.1 he.2.2
      exact ⟨l,fun _ _ _ => ⟨hl,m,hm,ha⟩⟩
    exact ⟨t,fun hn hj htl => (he ⟨hn,hj,htl⟩).elim⟩
  choose f hf using aux
  choose L hL hh using fun n => club_closed_below hd hu (f n)
  obtain ⟨u,htu⟩ := exists_gt t
  have hlim := strictLimitPoints_isClub hcf (stationary_isCofinal h.stationary)
  refine ⟨t,_,((PcfProject.isClub_Ici u).inter hcf hlim).inter hcf (IsClub.iInter hcf hω hL),
    fun i hi => ⟨htu.trans_le hi.1.1,hi.1.2,?_⟩⟩
  intro n hn j hj htj hji
  obtain ⟨hl,m,hm,ha⟩ := hf n j hn hj htj
  exact ⟨m,hm,f n j,hl,hh n i (mem_iInter.mp hi.2 n) j hji,ha⟩

end InfinitaryCombinatorics.PCF

/-!
# Observer cuts carrying the actual terminal value of the original tower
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
/-- The bound on earlier self sites is a consequence of the original
tower's interleaving. It does not constrain the late input points. -/
structure ObserverCut (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E S H : Set (Point δ))
    (d : ℕ) (t i : Point δ) (τ : Cardinal.{u}) : Prop where
  atlas : ObserverAtlas k μ G E S H d
  start : t < i
  limit : i ∈ StrictLimitPoints H
  inside : CapturedInside k G E S H d t i
  below : τ < μ
  low : ∀ j ∈ H, j < i → horizontalRow k 0 j < k i
  terminal : ∀ U, CutLaw H i U →
    HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)

theorem ObserverAtlas.cuts (ha : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (h : RecurrentPrefixTower k μ G E Q T V b) (hq : Q ⊆ E)
    (haddr : TowerAddresses k b T A id) (hs : S ⊆ A) :
    ∃ t M, IsClub M ∧ ∀ i ∈ T ∩ M, ObserverCut k μ G E S H d t i (b i) := by
  obtain ⟨t,M,hM,hcut⟩ := ha.close_captures hd hu
  refine ⟨t,M,hM,?_⟩
  rintro i ⟨hi,hiM⟩
  obtain ⟨hti,hl,hcap⟩ := hcut i hiM
  refine ⟨ha,hti,hl,hcap,(h.table.active i (h.active hi)).below,?_,?_⟩
  · intro j hj hji
    have hx := hs (ha.sub hj)
    have heq : horizontalRow k 0 j = b j := haddr.value j hx
    exact heq.trans_lt (h.interleaved _ (haddr.sub hx) _ hi hji)
  intro U hU
  exact haddr.terminal h hk hp ha.observer.system hq
    (hU.enlarge fun j hj => ⟨j,hs (ha.sub hj),rfl⟩)

theorem ObserverCut.values (h : ObserverCut k μ G E S H d t i τ)
    (hk : ∀ j, ℵ₀ ≤ k j) :
    ∃ U, CutLaw H i U ∧ ∃ w : ℕ → Cardinal.{u},
      ∀ m, HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length (w m)) := by
  obtain ⟨U,hu⟩ := prefix_cut_exists h.limit
  choose w _ hw using fun m => ultra_tcf_indexed (a := pairedRow k (fun _ => m))
    (fun j => finStep_regular (hk j) m) hu.ultra
  exact ⟨U,hu,w,hw⟩

end InfinitaryCombinatorics.PCF

/-!
# Lift fixed colours back to the source and catch the entire late source prefix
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
/-- Every permitted response really is attained on the original
input floor at the external cut, with an actual tail law. -/
theorem ObserverCut.attain (h : ObserverCut k μ G E S H d t i τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n) (hU : CutLaw H i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length ν)) :
    ∃ W, CutLaw (terminalFloor k G E n) i W ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length ν) :=
  hU.substitute_height hk hp (h.atlas.read n hn m hm) ht

theorem ObserverCut.absorb (h : ObserverCut k μ G E S H d t i τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n) (hU : CutLaw H i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length ν))
    (hl : l ∈ H) (hli : l < i) :
    G (finStep (k l) (m+1)) ⊆ G ν := by
  have hG := h.atlas.observer.system
  have he := U.eventually_and (U.eventually_and hU.sites (hU.finalSeg l hli))
    (pairedRow_generator hk hp hG hU.ultra ht)
  refine hG.transitive ν (l,m+1) ?_
  by_contra hneg
  exact hU.ultra.1.not_eventually_of_forall_not
    (fun j hj => hneg (hG.transitive ν (j,m+1) hj.2
      (h.atlas.nested n hn m hm _ hj.1.1.1 l hl hj.1.2))) he

theorem ObserverCut.late_cover (h : ObserverCut k μ G E S H d t i τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hU : CutLaw H i U)
    (hw : ∀ m, HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length (w m)))
    (hj : j ∈ terminalFloor k G E n) (htj : t < j) (hji : j < i) :
    ∃ m ∈ observedHeights k G E S n, (j,n+1) ∈ G (w m) := by
  obtain ⟨m,hm,l,hl,hli,he⟩ := h.inside n hn j hj htj hji
  exact ⟨m,hm,h.absorb hk hp hn hm hU (hw m) hl hli he⟩

end InfinitaryCombinatorics.PCF

/-!
# Domination in the actual generators, including every non-tail law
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
/-- Either the actual law reads below the cut or a *single* permissible
peak generator catches its input almost everywhere. The small part is
bounded by an earlier self site's terminal value. -/
theorem ObserverCut.law_cover (h : ObserverCut k μ G E S H d t i τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hU : CutLaw H i U)
    (hw : ∀ m, HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length (w m)))
    {J : Ideal (Point δ)} (hJ : J.IsUltrafilterDual)
    (hs : J.Eventually (· ∈ (terminalFloor k G E n ∩ Iio i : Set (Point δ))))
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => n)) J) (length ν)) :
    ν < k i ∨ ∃ m ∈ observedHeights k G E S n, J.Eventually fun j => (j,n+1) ∈ G (w m) := by
  classical
  rcases hJ.eventually_or_eventually_not (fun j => t < j) with hh | hh
  · have hf := h.atlas.finite n hn
    obtain ⟨m,hm,he⟩ := hJ.exists_eventually_of_finset_cover
      (P := fun m j => (j,n+1) ∈ G (w m)) hf.toFinset
      (J.eventually_mono (J.eventually_and hs hh) (fun j hj => by
        obtain ⟨m,hm,he⟩ := h.late_cover hk hp hn hU hw hj.1.1 hj.2 hj.1.2
        exact ⟨m,hf.mem_toFinset.mpr hm,he⟩))
    exact Or.inr ⟨m,hf.mem_toFinset.mp hm,he⟩
  obtain ⟨l,hl,htl,hli⟩ := h.limit.2 t h.start
  exact Or.inl ((pairedRow_le_of_generator hk hp h.atlas.observer.system hJ ht
    (J.eventually_mono (J.eventually_and hs hh) (fun j hj =>
      (h.atlas.source n hn).cover l (h.atlas.sub hl) j hj.1.1
        ((le_of_not_gt hj.2).trans_lt htl)))).trans_lt (h.low l hl hli))

/-- For any reading above the cut, even the whole generator of
its actual label is included in the chosen fixed-colour generator. -/
theorem ObserverCut.label_cover (h : ObserverCut k μ G E S H d t i τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hU : CutLaw H i U)
    (hw : ∀ m, HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length (w m)))
    (hs : OnSupport (pairedRow k (fun _ => n)) (terminalFloor k G E n ∩ Iio i) ν)
    (hlo : k i ≤ ν) :
    ∃ m ∈ observedHeights k G E S n, ν ≤ w m ∧ G ν ⊆ G (w m) := by
  have hG := h.atlas.observer.system
  obtain ⟨J,hJ,hneg,ht⟩ := hs
  have he : J.Eventually (· ∈ (terminalFloor k G E n ∩ Iio i : Set (Point δ))) :=
    (hJ.small_or_compl_small _).resolve_left hneg
  obtain ⟨m,hm,ha⟩ := (h.law_cover hk hp hn hU hw hJ he ht).resolve_left hlo.not_gt
  have hv : ν ≤ w m := pairedRow_le_of_generator hk hp hG hJ ht ha
  have hw' : w m ≤ τ := pairedRow_le_of_generator hk hp hG hU.ultra (hw m)
    (U.eventually_mono (U.eventually_and hU.sites
      (terminal_generator_large hk hp hG hU.ultra (h.terminal U hU))) fun j hj =>
      hG.transitive τ (j,0) hj.2 (h.atlas.observer.plateau.tail j (h.atlas.sub hj.1.1) m
        (hn.le.trans (h.atlas.lower n hn m hm))))
  obtain ⟨x,hx⟩ := (h.atlas.source n hn).rows ν
    (hv.trans_lt (hw'.trans_lt h.below)) ⟨J,hJ,fun hs => hneg
      (J.subset_small hs fun _ hj => hj.1),ht⟩
  have hr : rowArray k (x,n+1) = ν := hx
  have hmem : (x,n+1) ∈ pcfClosure (rowArray k) (G (w m)) := by
    change OnSupport (rowArray k) (G (w m)) (rowArray k (x,n+1))
    rw [hr]
    have hu' := hJ.pushforward (fun j => (j,n+1))
    exact ⟨_,hu',fun hs => (hu'.small_iff_not_eventually _).mp hs ha,
      (raw_height_iff hk hp hJ (fun _ => n) ν).mpr ht⟩
  exact ⟨m,hm,hv,hr ▸ hG.transitive _ (x,n+1) ((hG.closed _).subset hmem)⟩

end InfinitaryCombinatorics.PCF

/-!
# Exact maxima on the whole original eligible prefix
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
/-- The upper bound is over the entire prefix, not just the cut laws.
The attainment certificate is a tail law on that very same source. -/
structure ObservedMaximum (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ))
    (i : Point δ) (n : ℕ) (ν : Cardinal.{u}) : Prop where
  over : k i < ν
  tail : ∃ W, CutLaw (terminalFloor k G E n) i W ∧
    HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length ν)
  maximum : ∀ ξ, OnSupport (pairedRow k (fun _ => n))
    (terminalFloor k G E n ∩ Iio i) ξ → ξ ≤ ν

theorem ObserverCut.maximum (h : ObserverCut k μ G E S H d t i τ)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hn : d < n) (hU : CutLaw H i U)
    (hw : ∀ q, HasTrueCofinality (frame (pairedRow k (fun _ => q)) U) (length (w q)))
    (hm : m ∈ observedHeights k G E S n)
    (hmax : ∀ q ∈ observedHeights k G E S n, w q ≤ w m) :
    ObservedMaximum k G E i n (w m) := by
  have h0 j := (hu.trans (hk j)).le
  have hp j := (mk_ord_toType δ).trans_lt (hk j)
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) h.limit)
  have hlo := hU.lower hc hg hi (hc.singular hg hi hu (hk i))
    (fun j => finStep_regular (h0 j) m) (fun _ => lt_finStep_succ _ _) (hw m)
  refine ⟨hlo,h.attain h0 hp hn hm hU (hw m),?_⟩
  intro ξ hs
  rcases lt_or_ge ξ (k i) with hξ|hξ
  · exact (hξ.trans hlo).le
  obtain ⟨q,hq,hq',_⟩ := h.label_cover h0 hp hn hU hw hs hξ
  exact hq'.trans (hmax q hq)

end InfinitaryCombinatorics.PCF

/-!
# Select the maximizing external readings, without assuming numerical monotonicity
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
structure ObservedEnvelope (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E S H : Set (Point δ)) (d : ℕ)
    (i : Point δ) (τ : Cardinal.{u}) (p : ℕ → ℕ) (x : ℕ → Point δ) : Prop where
  readings : PeakReadings k μ G H p i τ x
  choice : ∀ r, p r ∈ observedHeights k G E S (d+r+1)
  maximum : ∀ r, ObservedMaximum k G E i (d+r+1) (finStep (k (x r)) (p r+1))
  original : ∀ r, finStep (k (x r)) (p r+1) ∈ range (pairedRow k (fun _ => d+r+1))

/-- Select by cardinal response, not by row number. The selector may
depend on the cut, but the finite menus and the observers do not. -/
theorem ObserverCut.envelope (h : ObserverCut k μ G E S H d t i τ)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k) :
    ∃ p x, ObservedEnvelope k μ G E S H d i τ p x := by
  have h0 j := (hu.trans (hk j)).le
  have hp j := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨U,hU,w,hw⟩ := h.values h0
  have hl (r : ℕ) : d < d+r+1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  choose p hm hmax using fun r => Set.exists_max_image _ w
    (h.atlas.finite _ (hl r)) (h.atlas.active _ (hl r))
  obtain ⟨x,hr⟩ := (h.atlas.grid hm).read h0 hp h.limit h.below h.terminal
  have hpeak (r : ℕ) :
      ObservedMaximum k G E i (d+r+1) (finStep (k (x r)) (p r+1)) := by
    have he : w (p r) = finStep (k (x r)) (p r+1) :=
      unique_tcf _ (hw (p r)) (hr.row r U hU)
    rw [← he]
    exact h.maximum hu hk hg hc (hl r) hU hw (hm r) (hmax r)
  refine ⟨p,x,hr,hm,hpeak,?_⟩
  intro r
  obtain ⟨W,hW,ht⟩ := (hpeak r).tail
  exact (h.atlas.source _ (hl r)).rows _ ((hr.le h0 hp r).trans_lt h.below)
    ⟨W,hW.ultra,fun hh => (hW.ultra.small_iff_not_eventually _).mp hh
      (W.eventually_mono hW.sites fun _ hj => hj.1),ht⟩

end InfinitaryCombinatorics.PCF

/-!
# A tower of maxima of the original eligible prefixes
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
/-- In the unshifted branch, the full eligible prefix maxima are
themselves a Fréchet representation of the original tower value.
The maxima are chosen anew at each cut; no address shift is imposed. -/
theorem RecurrentPrefixTower.observer_envelopes (h : RecurrentPrefixTower k μ G E Q T V b)
    {f r : ℕ → ℕ} (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hR : ReceiverData k μ C D G P r f) (hq : Q ⊆ E) (he : E ⊆ D)
    (hA : PcfProject.Stationary A) (ha : TowerAddresses k b T A id) :
    ∃ S ⊆ A, ∃ d H M, IsClub M ∧ ObserverAtlas k μ G E S H d ∧
      (∀ i ∈ T ∩ M, ∃ p x, ObservedEnvelope k μ G E S H d i (b i) p x) ∧
      PcfProject.Stationary {i ∈ T ∩ M | b i ∉ range (horizontalRow k 0) ∧
        omegaSquareStep (k i) < b i ∧ ∃ p x, ObservedEnvelope k μ G E S H d i (b i) p x ∧
          (∃ a, ∀ n ≥ a, omegaStep (k i) ≤ k (x n)) ∧
          ∀ Z : Set ℕ, IsCofinal Z →
            HasTrueCofinality (frame (peakValues k p x) (heightFr Z)) (length (b i))} := by
  have h0 j := (hu.trans (hk j)).le
  have hp j := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨S,hS,d,H,hg'⟩ := h.observer_atlas hd hu hk hg hc hR hq he hA ha
  obtain ⟨t,M,hM,hc'⟩ := hg'.cuts hd hu h0 hp h hq ha hS
  have hall (i) (hi : i ∈ T ∩ M) := (hc' i hi).envelope hu hk hg hc
  refine ⟨S,hS,d,H,M,hM,hg',hall,?_⟩
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  refine stationary_mono ?_ (stationary_inter_isClub hcf h.missed hM)
  rintro i ⟨⟨hi,hn⟩,hiM⟩
  obtain ⟨p,x,hx⟩ := hall i ⟨hi,hiM⟩
  exact ⟨⟨hi,hiM⟩,hn,h.sharp _ hi hn,p,x,hx,
    hx.readings.eventually_beyond hu hk hg hc hw hn,
    fun _ hz => hx.readings.frechet h0 hp hw hz⟩

end InfinitaryCombinatorics.PCF
