import InfinitaryCombinatorics.PCF.Sh805.CountablePanelLift
import InfinitaryCombinatorics.PCF.Sh805.TerminalTailPacket

/-!
# Finite true row labels on a prescribed terminal floor schedule
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
def FloorSchedule (q : ℕ → ℕ) : Prop :=
  (∀ n, q n ≤ n) ∧ ∀ d, ∃ a, ∀ n ≥ a, d ≤ q n

theorem FloorSchedule.diagonal : FloorSchedule id :=
  ⟨fun _ => le_rfl,fun d => ⟨d,fun _ hn => hn⟩⟩

structure GuardedLabels (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (q : ℕ → ℕ) (G : ℕ → Set (Point δ)) : Prop where
  finite : ∀ n, (G n).Finite
  labels : ∀ n, ∀ s ∈ G n, (s,n+1) ∈ B τ ∧ finStep (k s) (n+1) < τ ∧
    TailAddress k (terminalFloor k B R (q n)) i n s
  cover : ∃ a, ∀ n ≥ a, ∀ W, CutLaw (terminalFloor k B R (q n)) i W →
    (W.Eventually fun t => (t,n+1) ∈ B τ) → ∃ s ∈ G n, W.Eventually (RowTest k B n s)

theorem GuardedLabels.exists_cover (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (ht : τ < μ) (hi : ∃ j, j < i)
    (hr : ∀ n : ℕ, ∀ ν < μ, OnSupport (fun j => finStep (k j) (n+1)) R ν →
      ν ∈ range (fun j => finStep (k j) (n+1))) (q : ℕ → ℕ) :
    ∃ G, GuardedLabels k B R i τ q G := by
  choose Y hf hl hc using fun n => tail_address_cover hk hp hB ht hi
    (R := terminalFloor k B R (q n)) (n := n)
    (fun ν hν ho => hr n ν hν (ho.mono fun _ hx => hx.1))
  obtain ⟨a,ha⟩ := bounded_finStep_height τ
  refine ⟨fun n => {s ∈ Y n | a ≤ n},
    fun n => (hf n).subset (show {s ∈ Y n | a ≤ n} ⊆ Y n from fun _ h => h.1),?_,
    a,fun n hn W hW he => ?_⟩
  · intro n t ht'
    obtain ⟨hm,hv⟩ := hl n t ht'.1
    have ho : OnSupport (rowArray k) (B τ) (finStep (k t) (n+1)) :=
      subset_pcfClosure (rowArray_regular hk) _ hm
    exact ⟨hm,lt_of_le_of_ne (Order.lt_succ_iff.mp
      ((below_iff_onSupport (rowArray_regular hk)).mp (hB.generates _).small _ ho))
      (ha n ht'.2 _),hv⟩
  obtain ⟨s,hs,hev⟩ := hc n W hW he
  exact ⟨s,⟨hs,hn⟩,hev⟩

end InfinitaryCombinatorics.PCF

/-!
# Reflecting the scheduled covers to the original prefix
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
theorem GuardedLabels.catches (h : GuardedLabels k B R i τ q G)
    (hB : JechSystem (rowArray k) B) (ht : τ < μ) (hq : FloorSchedule q)
    (hdom : ∀ t ∈ R, t < i → (t,0) ∈ B τ)
    (ha : TerraceReflection k μ B R T) (hi : i ∈ T) :
    ∀ j ∈ T ∩ Iio i, ∃ a, ∀ n ≥ a, ∃ s ∈ G n, RowTest k B n s j := by
  intro j hj
  obtain ⟨Y,hY,d,hd,V,hV,hread⟩ := ha i hi j hj.1 hj.2
  obtain ⟨m,hm⟩ := hq.2 d
  obtain ⟨a,hc⟩ := h.cover
  refine ⟨max m a,fun n hn => ?_⟩
  have hdn := hm n (max_le_iff.mp hn).1
  have hs : Y ⊆ terminalFloor k B R (q n) := (hd.sub_floor hY).trans (terminalFloor_mono hdn)
  have he : V.Eventually fun t => (t,n+1) ∈ B τ :=
    V.eventually_mono hV.sites fun t hx =>
      hB.transitive _ (t,0) (hdom _ (hY hx.1) hx.2) (hd.tail t hx.1 _ (hdn.trans (hq.1 n)))
  obtain ⟨s,hs',hv⟩ := hc n (max_le_iff.mp hn).2 _ (hV.enlarge hs) he
  exact ⟨s,hs',hread n _ ((h.labels n s hs').2.1.trans ht) hv⟩

end InfinitaryCombinatorics.PCF

/-!
# Finite packet support by compression on every cofinal height set
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
theorem GuardedLabels.packet_bound (h : GuardedLabels k B R i τ q G) (S : Set ℕ) :
    packetIndex G S ⊆ B τ := by
  intro x hx
  obtain ⟨n,_,j,hj,rfl⟩ := mem_iUnion₂.mp hx
  exact (h.labels n _ hj).1

theorem GuardedLabels.support (h : GuardedLabels k B R i τ q G)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hq : FloorSchedule q)
    (hdom : ∀ t ∈ R, t < i → (t,0) ∈ B τ)
    (ha : TerraceReflection k μ B R T) (hi : i ∈ T)
    (hU : CutLaw T i U) (ht : TerminalDefect k μ U τ) :
    FiniteRowPacket k (R ∩ Iio i) τ G := by
  refine ⟨h.finite,fun n t hs => ⟨(h.labels n t hs).2.1,
    (h.labels n t hs).2.2.prefix.mono fun _ hj => ⟨hj.1.1,hj.2⟩⟩,
    (belowIdeal _ _).subset_small (hB.generates τ).small (h.packet_bound _),fun S hS => ?_⟩
  let X := {x | ∃ z ∈ packetIndex G S, x ∈ B (rowArray k z)}
  have he : OnSupport (rowArray k) X τ := by
    apply rowTrace_support hk hp hw hB (hU.on_prefix ht.value)
    intro j hj _ m
    obtain ⟨a,hg⟩ := h.catches hB ht.below hq hdom ha hi j hj
    obtain ⟨n,hn,hw'⟩ := hS (max a m)
    obtain ⟨s,hs,ht'⟩ := hg n (max_le_iff.mp hw').1
    exact ⟨n,(max_le_iff.mp hw').2,(s,n+1),mem_iUnion₂.mpr ⟨n,hn,s,hs,rfl⟩,ht'⟩
  exact hB.compress (rowArray_regular hk) (rowArray_progressive hk hp) he
    (h.packet_bound S) (fun _ hx => hx)

end InfinitaryCombinatorics.PCF

/-!
# All scheduled addresses stay at or above the source cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
theorem GuardedLabels.after (h : GuardedLabels k B R i τ q G)
    (hk : ∀ j, ℵ₀ ≤ k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular) (hj : j ∈ G n) : i ≤ j := by
  obtain ⟨V,hV,hv⟩ := (h.labels n _ hj).2.2
  have hlt := hV.lower hc hg hi hs (a := pairedRow k (fun _ => n))
    (fun t => rowArray_regular hk (t,n+1)) (fun t => lt_finStep_succ _ n) hv
  exact le_of_not_gt fun hj' => (finStep_lt (hg hj') hs (n+1)).not_ge hlt.le

theorem GuardedLabels.all_bands (h : GuardedLabels k B R i τ q G)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hm : τ ∉ range (horizontalRow k 0))
    (hf : FiniteRowPacket k (R ∩ Iio i) τ G)
    (hr : PersistentPacket k G Z γ τ) (m : ℕ) :
    omegaStep^[m] (k i) < γ := by
  have ht := hr.base_hits hf hk hp hw hm Subset.rfl hr.1
  induction m with
  | zero =>
    obtain ⟨n,_,s,hs',_,hx⟩ := ht 0 hr.2.1
    exact (hg.monotone (h.after hk hg hc hi hs hs')).trans_lt ((lt_omegaStep _).trans hx)
  | succ m ih =>
    obtain ⟨n,_,s,_,hlo,hup⟩ := ht _ ih
    rw [Function.iterate_succ_apply']
    exact (omegaStep_monotone hlo.le).trans_lt hup

end InfinitaryCombinatorics.PCF

/-!
# A later countable-cofinal receiver for every guard schedule
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
theorem GuardedLabels.receiver (h : GuardedLabels k B R i τ q G)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (ht : TerminalDefect k μ U τ) (hf : FiniteRowPacket k (R ∩ Iio i) τ G) :
    ∃ l Z, TailReceiver k i τ G l Z := by
  obtain ⟨Z,χ,hR⟩ := hf.persistent hk
  obtain ⟨t,htlim,rfl,hden⟩ := hR.location hf hk hp hg hc he hw ht.below ht.missing
  have hrep := hR.representable hf hk hp
  have hband := h.all_bands hk hp hg hc hi hs hw ht.missing hf hR
  exact ⟨t,Z,hg.lt_iff_lt.mp (hband 0),htlim,
    (hc.cof_eq_at hg htlim).symm.trans (hR.cof h.finite hk hp).2,hrep.1,hband,
    ⟨ciSup_le (fun n => (hband n).le),hrep.2.1,hrep.le_pp.trans_eq (ppGammaStrict_cof hrep.1)⟩,
    hR,hden⟩

end InfinitaryCombinatorics.PCF

/-!
# Choosing address witnesses with the gate on the selected row
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
structure GuardedReadout (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (q : ℕ → ℕ) (G : ℕ → Set (Point δ))
    (W : Point δ × ℕ → Ideal (Point δ)) : Prop where
  law : ∀ x, CutLaw R i (W x)
  entry : ∀ n, ∀ s ∈ G n, CutLaw (terminalFloor k B R (q n)) i (W (s,n+1)) ∧
    HasTrueCofinality (frame (pairedRow k (fun _ => n)) (W (s,n+1)))
      (length (finStep (k s) (n+1)))

theorem GuardedLabels.readout (h : GuardedLabels k B R i τ q G)
    (hu : CutLaw R i U) : ∃ W, GuardedReadout k B R i q G W := by
  classical
  have aux (n) (s) : ∃ V, CutLaw R i V ∧ (s ∈ G n →
      CutLaw (terminalFloor k B R (q n)) i V ∧ HasTrueCofinality
        (frame (pairedRow k (fun _ => n)) V) (length (finStep (k s) (n+1)))) := by
    by_cases hs : s ∈ G n
    · obtain ⟨V,hv,ht⟩ := (h.labels n s hs).2.2
      exact ⟨V,hv.enlarge (fun _ hj => hj.1),fun _ => ⟨hv,ht⟩⟩
    exact ⟨U,hu,fun hh => (hs hh).elim⟩
  choose V hv ha using aux
  exact ⟨fun x => V x.2.pred x.1,fun _ => hv _ _,fun n s => ha n s⟩

theorem GuardedReadout.join (h : GuardedReadout k B R i q G W)
    (hu : H.IsUltrafilterDual) : CutLaw R i (H.fubini W) := by
  refine ⟨hu.fubini W (fun j => (h.law j).ultra),?_,?_⟩
  · exact (Ideal.fubini_eventually_iff H W _).mpr (H.eventually_of_forall fun j => (h.law j).sites)
  intro t ht
  exact (Ideal.fubini_eventually_iff H W _).mpr
    (H.eventually_of_forall fun j => (h.law j).finalSeg _ ht)

end InfinitaryCombinatorics.PCF

/-!
# The complete Fubini margin dominates the packet, without a common low cover
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
theorem GuardedReadout.reflect (h : GuardedReadout k B R i q G W)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hq : FloorSchedule q)
    (hs : H.Eventually (· ∈ (packetIndex G univ)))
    (he : (H.fubini W).Eventually fun t => (t,0) ∈ B ν) : H.Eventually (· ∈ (B ν)) := by
  apply H.eventually_mono (H.eventually_and hs ((Ideal.fubini_eventually_iff H W _).mp he))
  rintro x ⟨hx,hw⟩
  obtain ⟨n,_,s,hs',rfl⟩ := mem_iUnion₂.mp hx
  obtain ⟨hv,ht⟩ := h.entry n s hs'
  have ha : (W (s,n+1)).Eventually fun j => (j,n+1) ∈ B ν :=
    (W _).eventually_mono ((W _).eventually_and hv.sites hw)
      fun t hy => hB.transitive _ (t,0) hy.2 (hy.1.1.2 _ (hq.1 n))
  have hz := hv.ultra.pushforward (fun j => (j,n+1))
  apply ((hB.closed _).subset : pcfClosure (rowArray k) (B ν) ⊆ _)
  exact ⟨_,hz,fun hh => (hz.small_iff_not_eventually _).mp hh ha,
    (raw_height_iff hk hp hv.ultra (fun _ => n) _).mpr ht⟩

theorem GuardedReadout.sandwich (h : GuardedReadout k B R i q G W)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hq : FloorSchedule q)
    (hRE : R ⊆ E) (htop : PrefixTop k E i τ)
    (hu : H.IsUltrafilterDual) (hs : H.Eventually (· ∈ (packetIndex G univ)))
    (ht : HasTrueCofinality (frame (rowArray k) H) (length γ))
    (hv : HasTrueCofinality (frame (horizontalRow k 0) (H.fubini W)) (length ν)) :
    γ ≤ ν ∧ ν ≤ τ :=
  ⟨hB.tcf_le_of_mem hu ht (h.reflect hk hp hB hq hs
    (terminal_generator_large hk hp hB (h.join hu).ultra hv)),
    htop.2 _ (((h.join hu).enlarge hRE).on_prefix hv)⟩

end InfinitaryCombinatorics.PCF

/-!
# Reading the same terminal value for all outer tests of maximal packet value
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
theorem GuardedReadout.margin (h : GuardedReadout k B R i q G W)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hq : FloorSchedule q)
    (hRE : R ⊆ E) (htop : PrefixTop k E i τ)
    (hu : H.IsUltrafilterDual) (hs : H.Eventually (· ∈ (packetIndex G univ)))
    (ht : HasTrueCofinality (frame (rowArray k) H) (length τ)) :
    HasTrueCofinality (frame (horizontalRow k 0) (H.fubini W)) (length τ) := by
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) (h.join hu).ultra
  obtain ⟨hle,hge⟩ := h.sandwich hk hp hB hq hRE htop hu hs ht hρ
  exact le_antisymm hge hle ▸ hρ

theorem GuardedReadout.profile (h : GuardedReadout k B R i q G W)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hq : FloorSchedule q)
    (hRE : R ⊆ E) (htop : PrefixTop k E i τ)
    (hv : ∀ x, HasTrueCofinality (frame (horizontalRow k 0) (W x)) (length (c x)))
    (hu : H.IsUltrafilterDual) (hs : H.Eventually (· ∈ (packetIndex G univ)))
    (ht : HasTrueCofinality (frame (rowArray k) H) (length τ)) :
    HasTrueCofinality (frame c H) (length τ) := by
  have hr (x) : (c x).IsRegular := by
    obtain ⟨ρ,hρ,ht'⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
      (fun t => rowArray_regular hk (t,0)) (h.law x).ultra
    exact unique_tcf _ ht' (hv x) ▸ hρ
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed hr hu
  have hf := fubini_tcf (a := horizontalRow k 0)
    (fun x => rowArray_regular hk (x,0)) (fun x => rowArray_progressive hk hp (x,0))
    W (fun x => (h.law x).ultra) hv hu hρ
  exact unique_tcf _ hf (h.margin hk hp hB hq hRE htop hu hs ht) ▸ hρ

end InfinitaryCombinatorics.PCF

/-!
# The measured height pushforward and its entire family of inner profiles
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
structure GuardedEdge (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (q : ℕ → ℕ)
    (G : ℕ → Set (Point δ)) (l : Point δ) (Z : Set ℕ) : Prop where
  labels : GuardedLabels k B R i τ q G
  packet : FiniteRowPacket k (R ∩ Iio i) τ G
  receiver : TailReceiver k i τ G l Z
  witnesses : ∃ W, GuardedReadout k B R i q G W
  test : ∀ W, GuardedReadout k B R i q G W →
    ∃ c : Point δ × ℕ → Cardinal.{u},
      (∀ x, HasTrueCofinality (frame (horizontalRow k 0) (W x)) (length (c x)) ∧
        c x ≤ τ ∧ (c x < τ → c x ∈ range (horizontalRow k 0))) ∧
      ∀ H, Ideal.IsUltrafilterDual H → H.Eventually (· ∈ (packetIndex G univ)) →
        HasTrueCofinality (frame (rowArray k) H) (length τ) →
        CutLaw R i (H.fubini W) ∧
        HasTrueCofinality (frame (horizontalRow k 0) (H.fubini W)) (length τ) ∧
        HasTrueCofinality (frame c H) (length τ)

theorem GuardedEdge.lift (h : GuardedEdge k B R i τ q G l Z)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    {J : Ideal ℕ} (hd : J.IsUltrafilterDual) (he : J.Eventually (· ∈ Z))
    (htail : ∀ m, J.Eventually fun n => m ≤ n) :
    ∃ H : Ideal (Point δ × ℕ), H.IsUltrafilterDual ∧
      (∀ S : Set ℕ, H.Eventually (· ∈ (packetIndex G S)) ↔ J.Eventually (· ∈ S)) ∧
      H.Eventually (fun p => rowArray k p < k l) ∧
      (∀ ξ < k l, H.Eventually (fun p => ξ < rowArray k p)) ∧
      HasTrueCofinality (frame (rowArray k) H) (length τ) ∧
      ∀ W, GuardedReadout k B R i q G W → CutLaw R i (H.fubini W) ∧
        HasTrueCofinality (frame (horizontalRow k 0) (H.fubini W)) (length τ) := by
  obtain ⟨H,hH,hpush,hlo,hhi,hv⟩ :=
    h.receiver.persistent.lift_ultra h.packet hk hp hd he htail
  refine ⟨H,hH,hpush,hlo,hhi,hv,fun W hW => ?_⟩
  obtain ⟨c,_,hc⟩ := h.test W hW
  obtain ⟨ha,hb,_⟩ := hc H hH ((hpush univ).mpr (J.eventually_of_forall fun _ => trivial)) hv
  exact ⟨ha,hb⟩

end InfinitaryCombinatorics.PCF

/-!
# Lifting all prescribed height laws back to the source terminal row
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
theorem ReceiverData.guarded_edges (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) :
    ∃ T ⊆ R, IsClub T ∧ ∀ i ∈ T, ∀ U τ, CutLaw T i U → TerminalDefect k μ U τ →
      ∀ q, FloorSchedule q → ∃ G l Z, GuardedEdge k B R i τ q G l Z := by
  obtain ⟨T,ht,hT,ha⟩ := h.reflect_subclub hd hu hk hg hc hw hR (hRE.trans hED)
  refine ⟨T,ht,hT,fun i hi U τ hU hv q hq => ?_⟩
  have hl := hU.enlarge ht
  have hdom := hdm _ _ _ hl hv
  have htop := hdom.2.1
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have hlim := h.limits i (hED (hRE (ht hi)))
  obtain ⟨G,hG⟩ := GuardedLabels.exists_cover h0 hp h.system hv.below hl.strict_limit.1
    (R := R) (fun n ν hν ho => h.rows n ν hν (ho.mono (hRE.trans (hED.trans h.sub)))) q
  have hf := hG.support h0 hp hw h.system hq (fun t ht' => hdom.1 t (hRE ht')) ha hi hU hv
  obtain ⟨l,Z,hr⟩ := hG.receiver h0 hp hg hc he hlim (hc.singular hg hlim hu (hk i)) hw hv hf
  refine ⟨G,l,Z,hG,hf,hr,hG.readout hl,fun W hW => ?_⟩
  choose c _ hc' using fun x => ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular h0 (t,0)) (hW.law x).ultra
  exact ⟨c,fun x => ⟨hc' x,hdm.on_cut hRE htop hv.below ⟨W x,hW.law x,hc' x⟩⟩,
    fun H hu' hs hv' => ⟨hW.join hu',hW.margin h0 hp h.system hq hRE htop hu' hs hv',
      hW.profile h0 hp h.system hq hRE htop hc' hu' hs hv'⟩⟩

end InfinitaryCombinatorics.PCF
