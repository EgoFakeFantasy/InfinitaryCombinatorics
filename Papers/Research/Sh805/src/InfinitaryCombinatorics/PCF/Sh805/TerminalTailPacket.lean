import InfinitaryCombinatorics.PCF.Sh805.DominantTerminalPanel

/-!
# A finite compact cover by labels on the original cut

Use the filter containing the whole trace on R below i and
every strict tail there. A bound from PCF of an arbitrary older
support would not force a true cofinality on this filter base.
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
def TailAddress (k : Point δ → Cardinal.{u}) (R : Set (Point δ))
    (i : Point δ) (n : ℕ) (t : Point δ) : Prop :=
  AtTail (pairedRow k (fun _ => n)) R i (finStep (k t) (n+1))

def RowTest (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (n : ℕ) (t j : Point δ) : Prop :=
  (j,n+1) ∈ B (finStep (k t) (n+1))

theorem tail_address_cover (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (ht : τ < μ) (hi : ∃ j, j < i)
    (hr : ∀ ν < μ, OnSupport (fun j => finStep (k j) (n+1)) R ν →
      ν ∈ range (fun j => finStep (k j) (n+1))) :
    ∃ Y : Set (Point δ), Y.Finite ∧ (∀ s ∈ Y, (s,n+1) ∈ B τ ∧ TailAddress k R i n s) ∧
      ∀ W, CutLaw R i W → (W.Eventually fun t => (t,n+1) ∈ B τ) →
        ∃ s ∈ Y, W.Eventually (RowTest k B n s) := by
  classical
  let X := {j ∈ R ∩ Iio i | (j,n+1) ∈ B τ}
  let J := cutWindow X i hi
  let K := {s : Point δ // (s,n+1) ∈ B τ ∧ TailAddress k R i n s}
  let Q (s : K) := RowTest k B n s.val
  have hex : ∃ A : Finset K, J.Eventually (finitePredicateUnion Q A) := by
    by_contra hn
    have hA (A : Finset K) : (J.extendBy (finitePredicateUnion Q A)).IsProper :=
      by
        rw [Ideal.extendBy_isProper_iff_not_eventually]
        exact fun h => hn ⟨A,h⟩
    obtain ⟨W,hw,hle,hsm⟩ := exists_ultrafilterDual_ideal_extending_family J Q hA
    obtain ⟨hl,hx⟩ := cutWindow.law hw hle (C := R)
      (show X ⊆ R ∩ Iio i from fun _ h => h.1)
    have he : W.Eventually fun t => (t,n+1) ∈ B τ := W.eventually_mono hx fun _ hy => hy.2
    obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed
      (a := pairedRow k (fun _ => n)) (fun j => rowArray_regular hk (j,n+1)) hw
    have hlt := (pairedRow_le_of_generator hk hp hB hw hν he).trans_lt ht
    have ha : AtTail (pairedRow k (fun _ => n)) R i ν := ⟨W,hl,hν⟩
    obtain ⟨s,hs⟩ := hr ν hlt ha.onSupport
    have hs' : rowArray k (s,n+1) = ν := hs
    have hm : (s,n+1) ∈ B τ := by
      apply ((hB.closed _).subset : pcfClosure (rowArray k) (B τ) ⊆ _)
      change OnSupport (rowArray k) (B τ) (rowArray k (s,n+1))
      rw [hs']
      have hz := hw.pushforward (fun j => (j,n+1))
      exact ⟨_,hz,fun hh => (hz.small_iff_not_eventually _).mp hh he,
        (raw_height_iff hk hp hw (fun _ => n) ν).mpr hν⟩
    change finStep (k s) (n+1) = ν at hs
    have hes : TailAddress k R i n s := by
      unfold TailAddress
      rw [hs]
      exact ha
    apply (hw.small_iff_not_eventually _).mp (hsm ⟨s,hm,hes⟩)
    change W.Eventually (fun t => (t,n+1) ∈ B (finStep (k s) (n+1)))
    rw [hs]
    exact pairedRow_generator hk hp hB hw hν
  obtain ⟨A,t,hti,hcover⟩ := hex
  refine ⟨Subtype.val '' (A : Set K),A.finite_toSet.image _,?_,?_⟩
  · rintro _ ⟨s,_,rfl⟩
    exact s.property
  intro W hW he
  have hcov : W.Eventually (finitePredicateUnion Q A) :=
    W.eventually_mono (W.eventually_and (W.eventually_and hW.sites he) (hW.finalSeg t hti))
      fun _ h => not_not.mp (hcover _ h.1 h.2)
  obtain ⟨s,hs,hs'⟩ := hW.ultra.exists_eventually_of_finset_cover (P := Q) A hcov
  exact ⟨s.val,⟨s,hs,rfl⟩,hs'⟩

end InfinitaryCombinatorics.PCF

/-!
# Strictly lower tail addresses on every late row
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
theorem TailAddress.prefix (h : TailAddress k R i n j) :
    OnSupport (fun t => finStep (k t) (n+1)) (R ∩ Iio i) (finStep (k j) (n+1)) := by
  obtain ⟨W,hW,hw⟩ := h
  exact ⟨W,hW.ultra,fun hn => (hW.ultra.small_iff_not_eventually _).mp hn hW.sites,hw⟩

structure TailWindow (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (G : ℕ → Set (Point δ)) : Prop where
  finite : ∀ n, (G n).Finite
  labels : ∀ n, ∀ t ∈ G n, (t,n+1) ∈ B τ ∧ finStep (k t) (n+1) < τ ∧ TailAddress k R i n t
  cover : ∃ d, ∀ n ≥ d, ∀ W, CutLaw R i W → (W.Eventually fun t => (t,n+1) ∈ B τ) →
    ∃ s ∈ G n, W.Eventually (RowTest k B n s)

theorem tailWindow_exists (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (ht : τ < μ) (hi : ∃ j, j < i)
    (hr : ∀ n : ℕ, ∀ ν < μ, OnSupport (fun j => finStep (k j) (n+1)) R ν →
      ν ∈ range (fun j => finStep (k j) (n+1))) :
    ∃ G, TailWindow k B R i τ G := by
  choose Y hf hl hc using fun n => tail_address_cover hk hp hB ht hi (hr n)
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
# Select the actual tail addresses first

Only use a fallback on pairs where no single address reads
both the outer site and its assigned inner tail law.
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
def PanelRequest (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (G : ℕ → Set (Point δ)) (V : Point δ → Ideal (Point δ))
    (j : Point δ) (n : ℕ) (t : Point δ) : Prop :=
  t ∈ G n ∧ RowTest k B n t j ∧ (V j).Eventually (RowTest k B n t)

theorem TailWindow.preference (h : TailWindow k B R i τ G)
    (hf : FinitePacketMap k (R ∩ Iio i) τ B F z) (V : Point δ → Ideal (Point δ)) :
    ∃ y, FinitePacketMap k (R ∩ Iio i) τ B (fun n => F n ∪ G n) y ∧
      ∀ j n, (∃ t, PanelRequest k B G V j n t) → PanelRequest k B G V j n (y j n) := by
  classical
  have hex (j : Point δ) (n : ℕ) : ∃ t, (t = z j n ∨ PanelRequest k B G V j n t) ∧
      ((∃ s, PanelRequest k B G V j n s) → PanelRequest k B G V j n t) := by
    by_cases ha : ∃ t, PanelRequest k B G V j n t
    · obtain ⟨t,ht⟩ := ha
      exact ⟨t,.inr ht,fun _ => ht⟩
    exact ⟨z j n,.inl rfl,fun hb => (ha hb).elim⟩
  choose y hy hy' using hex
  refine ⟨y,⟨fun n => (hf.finite n).union (h.finite n),?_,?_⟩,hy'⟩
  · rintro n t (ht|ht)
    · exact hf.label n t ht
    obtain ⟨hm,hl,ha⟩ := h.labels n t ht
    exact ⟨hm,hl,ha.prefix⟩
  intro j hj hm
  obtain ⟨a,ha⟩ := hf.trace _ hj hm
  refine ⟨a,fun n hn => ?_⟩
  rcases hy j n with he|he
  · rw [he]
    exact ⟨.inl (ha n hn).1,(ha n hn).2⟩
  exact ⟨.inr he.1,he.2.1⟩

end InfinitaryCombinatorics.PCF

/-!
# Every late height sees an actual request on almost all sites

The height threshold may vary with the assigned trace plateau.
The inner law stays on the original R below i.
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
theorem TerminalPanel.requests (h : TerminalPanel k μ B R i U V b)
    (hB : JechSystem (rowArray k) B) (hτ : τ < μ)
    (hdom : ∀ t ∈ R, t < i → (t,0) ∈ B τ)
    (hw : TailWindow k B R i τ G) :
    U.Eventually fun j => ∃ a : ℕ, ∀ n ≥ a, ∃ t, PanelRequest k B G V j n t := by
  obtain ⟨a,ha⟩ := hw.cover
  apply U.eventually_mono h.anchored
  rintro j ⟨Y,hy,d,hY,hcut,hread⟩
  refine ⟨max a d,fun n hn => ?_⟩
  have he : (V j).Eventually fun x => (x,n+1) ∈ B τ := by
    apply (V j).eventually_mono hcut.sites
    rintro x ⟨hx,hxi⟩
    exact hB.transitive _ (x,0) (hdom x (hy hx) hxi)
      (hY.tail x hx n (max_le_iff.mp hn).2)
  obtain ⟨s,hs,hv⟩ := ha n (max_le_iff.mp hn).1 (V j) (h.law j) he
  exact ⟨s,hs,hread n _ ((hw.labels n s hs).2.1.trans hτ) hv,hv⟩

structure PanelPacket (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u})
    (G : ℕ → Set (Point δ)) (V : Point δ → Ideal (Point δ))
    (F : ℕ → Set (Point δ)) (y : Point δ → ℕ → Point δ) : Prop where
  packet : FinitePacketMap k (R ∩ Iio i) τ B F y
  chosen : U.Eventually fun j => ∃ a : ℕ, ∀ n ≥ a, PanelRequest k B G V j n (y j n)

theorem TerminalPanel.packet (h : TerminalPanel k μ B R i U V b)
    (hB : JechSystem (rowArray k) B) (hτ : τ < μ)
    (hdom : ∀ t ∈ R, t < i → (t,0) ∈ B τ)
    (hw : TailWindow k B R i τ G) (hf : FinitePacketMap k (R ∩ Iio i) τ B F z) :
    ∃ y, PanelPacket k B R i U τ G V (fun n => F n ∪ G n) y := by
  obtain ⟨y,hmap,hy⟩ := hw.preference hf V
  exact ⟨y,hmap,U.eventually_mono (h.requests hB hτ hdom hw) fun j hj =>
    let ⟨a,ha⟩ := hj
    ⟨a,fun n hn => hy j n (ha _ hn)⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# The same chosen address dominates the actual inner cofinality

No height-dependent replacement of the inner law is used.
The comparison transfers every block test separately.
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
theorem PanelPacket.growth (h : PanelPacket k B R i U τ G V F y)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hx : ExactPanel k μ B R i U τ V b)
    (m : ℕ) :
    U.Eventually fun j => ∃ a : ℕ, ∀ n ≥ a,
      y j n ∈ G n ∧ omegaStep^[m] (k i) ≤ k (y j n) := by
  apply U.eventually_mono (U.eventually_and h.chosen (hx.exits m))
  rintro j ⟨⟨a,ha⟩,σ,_,_,d,hd⟩
  refine ⟨max a d,fun n hn => ?_⟩
  have hc := ha n (max_le_iff.mp hn).1
  obtain ⟨t,ht,_,_,hv⟩ := hd n (max_le_iff.mp hn).2
  have hle := pairedRow_le_of_generator hk hp hB (hx.law j).ultra hv hc.2.2
  exact ⟨hc.1,ht.trans ((finStep_strictMono_base (n+1)).le_iff_le.mp hle)⟩

theorem PanelPacket.above (h : PanelPacket k B R i U τ G V F y)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hx : ExactPanel k μ B R i U τ V b)
    (hu : U.IsUltrafilterDual) (hc : UniformPacketCut k y U Z γ) (m : ℕ) :
    omegaStep^[m] (k i) < γ := by
  by_contra hn
  apply hu.1.not_eventually_false
  apply U.eventually_mono (U.eventually_and (h.growth hk hp hB hx m)
    (hc.1.2 Z Subset.rfl hc.1.1))
  rintro j ⟨⟨a,ha⟩,hz⟩
  obtain ⟨n,⟨_,hln⟩,hge⟩ := hz a
  exact hn (((ha n hge).2.trans_lt (lt_finStep_succ (k (y j n)) n)).trans hln)

end InfinitaryCombinatorics.PCF

/-!
# Discard all fallback addresses without losing the true value

We do this inside the very same row-tail sum. The set of
heights on which an extra predicate holds need only be
cofinal at almost all outer sites.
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
theorem PanelPacket.support (h : PanelPacket k B R i U τ G V F y)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : CutLaw R i U) (ht : TerminalDefect k μ U τ)
    {H : Set (Point δ × ℕ)}
    (he : U.Eventually fun j => IsCofinal {n ∈ L | packetCoord y j n ∈ H}) :
    OnSupport (rowArray k) (packetIndex G L ∩ H) τ := by
  have hb : U.Eventually fun j =>
      IsCofinal {n ∈ L | packetCoord y j n ∈ packetIndex G L ∩ H} := by
    apply U.eventually_mono (U.eventually_and h.chosen he)
    rintro j ⟨⟨a,ha⟩,hc⟩ m
    obtain ⟨n,⟨hL,hH⟩,hn⟩ := hc (max a m)
    exact ⟨n,⟨hL,mem_iUnion₂.mpr ⟨n,hL,y j n,(ha n (max_le_iff.mp hn).1).1,rfl⟩,hH⟩,
      (max_le_iff.mp hn).2⟩
  exact (h.packet.support hk hp hw hB hu.ultra hu.sites ht.value hb).mono inter_subset_right

theorem PanelPacket.finite_rows (h : PanelPacket k B R i U τ G V F y)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : CutLaw R i U) (ht : TerminalDefect k μ U τ)
    (hg : TailWindow k B R i τ G) :
    FiniteRowPacket k (R ∩ Iio i) τ G := by
  refine ⟨hg.finite,fun n t hs => ⟨(hg.labels n t hs).2.1,(hg.labels n t hs).2.2.prefix⟩,
    ?_,fun S hs => ?_⟩
  · apply (belowIdeal _ _).subset_small (hB.generates τ).small
    intro x hx
    obtain ⟨n,_,j,hj,rfl⟩ := mem_iUnion₂.mp hx
    exact (hg.labels n _ hj).1
  refine (h.support hk hp hw hB hu ht (L := S) (H := univ) ?_).mono inter_subset_left
  apply U.eventually_of_forall
  intro _ m
  obtain ⟨n,hn,hge⟩ := hs m
  exact ⟨n,⟨hn,trivial⟩,hge⟩

end InfinitaryCombinatorics.PCF

/-!
# One finite tail family survives every cofinal thinning

These labels come from genuine original-height tail products.
There is no free choice of a different label family for a
thinning or for a lower bound.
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
theorem PanelPacket.persistent (h : PanelPacket k B R i U τ G V F y)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : CutLaw R i U) (ht : TerminalDefect k μ U τ)
    (hc : UniformPacketCut k y U Z γ) (hγ : 0 < γ) :
    PersistentPacket k G Z γ τ := by
  refine ⟨hc.1.1,hγ,fun S hs hS ξ hξ => h.support hk hp hw hB hu ht ?_⟩
  apply U.eventually_mono (U.eventually_and (hc.2 ξ hξ) (hc.1.2 S hs hS))
  rintro j ⟨⟨a,ha⟩,hr⟩ m
  obtain ⟨n,⟨hn,hlt⟩,hle⟩ := hr (max a m)
  exact ⟨n,⟨hn,ha n (max_le_iff.mp hle).1 (hs hn),hlt⟩,(max_le_iff.mp hle).2⟩

structure TailReceiver (k : Point δ → Cardinal.{u}) (i : Point δ) (τ : Cardinal.{u})
    (G : ℕ → Set (Point δ)) (l : Point δ) (Z : Set ℕ) : Prop where
  later : i < l
  limit : Order.IsSuccLimit l
  cofinality : Order.cof (Iio l) = ℵ₀
  singular : (k l).IsSingular
  bands : ∀ m : ℕ, omegaStep^[m] (k i) < k l
  bounds : omegaSquareStep (k i) ≤ k l ∧ k l < τ ∧ τ ≤ pseudopower (k l)
  persistent : PersistentPacket k G Z (k l) τ
  dense : ∀ ξ < k l, ∃ a : ℕ, ∀ n ∈ Z, a ≤ n → ∃ j ∈ G n, ξ < k j ∧ j < l

end InfinitaryCombinatorics.PCF

/-!
# A countable cofinality receiver strictly beyond the defective cut

The finite family consists only of true tail addresses. Fallback
labels from bounded prefixes are not retained in either the
persistent packet or its density statement.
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
theorem PanelPacket.receiver (h : PanelPacket k B R i U τ G V F y)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : CutLaw R i U) (ht : TerminalDefect k μ U τ)
    (hG : TailWindow k B R i τ G) (hx : ExactPanel k μ B R i U τ V b) :
    ∃ l Z, TailReceiver k i τ G l Z ∧ UniformPacketCut k y U Z (k l) := by
  obtain ⟨Z,χ,hf,hcut⟩ := h.packet.uniform hk hp hw hB hu.ultra hu.sites ht.value
  have hR := h.persistent hk hp hw hB hu ht hcut hf.2.1
  have hF := h.finite_rows hk hp hw hB hu ht hG
  obtain ⟨t,htlim,rfl,hden⟩ := hR.location hF hk hp hg hc he hw ht.below ht.missing
  have hrep := hR.representable hF hk hp
  have hband := h.above hk hp hB hx hu.ultra hcut
  exact ⟨t,Z,⟨hg.lt_iff_lt.mp (hband 0),htlim,
    (hc.cof_eq_at hg htlim).symm.trans (hR.cof hG.finite hk hp).2,hrep.1,hband,
    ⟨ciSup_le (fun n => (hband n).le),hrep.2.1,hrep.le_pp.trans_eq (ppGammaStrict_cof hrep.1)⟩,
    hR,hden⟩,hcut⟩

theorem TailReceiver.true_hits (h : TailReceiver k i τ G l Z)
    (hw : TailWindow k B R i τ G) (ξ : Cardinal.{u}) (hξ : ξ < k l) :
    ∃ a : ℕ, ∀ n ∈ Z, a ≤ n → ∃ j < l, ξ < k j ∧ finStep (k j) (n+1) < τ ∧
      AtTail (pairedRow k (fun _ => n)) R i (finStep (k j) (n+1)) := by
  obtain ⟨a,ha⟩ := h.dense _ hξ
  refine ⟨a,fun n hn hge => ?_⟩
  obtain ⟨j,hj,hx,hl⟩ := ha n hn hge
  exact ⟨j,hl,hx,(hw.labels n j hj).2⟩

end InfinitaryCombinatorics.PCF

/-!
# True tail packets in both branches of the dominant alternative

The original law on the refined club is arbitrary. Its terminal
value is not replaced. The finite windows may be fixed before
choosing the reflected panel; the resulting countable cut does
not have to belong to the club.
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
def TailPacketsAt (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u}) : Prop :=
  ∃ G, TailWindow k B R i τ G ∧ FiniteRowPacket k (R ∩ Iio i) τ G ∧
    ∃ l Z, TailReceiver k i τ G l Z ∧ ∃ V b F y, ExactPanel k μ B R i U τ V b ∧
      PanelPacket k B R i U τ G V F y ∧ UniformPacketCut k y U Z (k l)

theorem PanelAt.tail_packets (h : PanelAt k μ B R i U τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : CutLaw R i U) (ht : TerminalDefect k μ U τ)
    (hdom : ∀ t ∈ R, t < i → (t,0) ∈ B τ)
    (hr : ∀ n : ℕ, ∀ ν < μ, OnSupport (fun j => finStep (k j) (n+1)) R ν →
      ν ∈ range (fun j => finStep (k j) (n+1))) : TailPacketsAt k μ B R i U τ := by
  letI : Nonempty (Point δ) := ⟨i⟩
  obtain ⟨G,hG⟩ := tailWindow_exists hk hp hB ht.below hu.strict_limit.1 hr
  obtain ⟨F,z,hf⟩ := finitePacketMap_exists hk hp hw hB ht.below (C := R ∩ Iio i)
    (fun n ρ hl ho => hr n ρ hl (ho.mono inter_subset_left))
  obtain ⟨V,b,hx,_⟩ := h
  obtain ⟨y,hy⟩ := hx.toTerminalPanel.packet hB ht.below hdom hG hf
  obtain ⟨l,Z,hrec,hcut⟩ := hy.receiver hk hp hg hc he hw hB hu ht hG hx
  exact ⟨G,hG,hy.finite_rows hk hp hw hB hu ht hG,l,Z,hrec,V,b,_,y,hx,hy,hcut⟩

theorem ReceiverData.tail_packets (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R) :
    ∃ T ⊆ R, IsClub T ∧ SharpDefects k μ B R T ∧ ∀ i U τ, CutLaw T i U →
      TerminalDefect k μ U τ → TailPacketsAt k μ B R i U τ := by
  obtain ⟨T,ht,hT,hsh,hp⟩ := h.exact_panels hd hu hk hc hg he hw hdm hRE hED hR
  refine ⟨T,ht,hT,hsh,fun i U τ hU hv => ?_⟩
  have hr := hU.enlarge ht
  exact (hp i U τ hU hv).tail_packets (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j)) hg hc he hw h.system hr hv
    (fun j hj => (hdm i U τ hr hv).1 j (hRE hj))
    (fun n ν hl ho => h.rows n ν hl (ho.mono (hRE.trans (hED.trans h.sub))))

end InfinitaryCombinatorics.PCF
