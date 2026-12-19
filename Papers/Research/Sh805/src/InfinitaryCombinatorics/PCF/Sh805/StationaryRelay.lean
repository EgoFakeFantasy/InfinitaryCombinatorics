import InfinitaryCombinatorics.PCF.Sh805.CommonFrechetReturn
import InfinitaryCombinatorics.PCF.Sh805.OrderedAnchor

/-!
# The actual inner cardinal table on the disjoint right gaps
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}
  {L : ℕ → Point δ → Cardinal.{u}} {g : ℕ → Point δ → Point δ}
  {T : Set (Point δ)} {e f : ℕ → Point δ}
  {n a R : ℕ} {c b z : ℕ → Cardinal.{u}} {t : Point δ}

/-- L n j is the true reading, on V j, of the original row n.
No modification is made above the ambient cutoff. -/
structure GapReadings (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ))
    (y : Point δ → Point δ) (V : Point δ → Ideal (Point δ))
    (L : ℕ → Point δ → Cardinal.{u}) : Prop where
  size : ∀ n j, (L n j).IsRegular ∧ #(Point δ) < L n j
  value : ∀ n j, HasTrueCofinality (frame (horizontalRow k n) (V j)) (length (L n j))
  above : ∀ n j, j ∈ E → k (y j) < L n j
  hit : ∀ n j, j ∈ E → L n j < μ → (j,n) ∈ G (L n j)

theorem OrderedGap.readings (w : OrderedGap k μ G C E d y q V)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) :
    ∃ L, GapReadings k μ G E y V L := by
  have hr (n j) : (horizontalRow k n j).IsRegular := rowArray_regular ha (j,n)
  choose L hL ht using fun n j => ultra_tcf_indexed (hr n) (w.ultra j)
  refine ⟨L,?_,ht,?_,?_⟩
  · intro n j
    have h : OnSupport (horizontalRow k n) univ (L n j) :=
      ⟨V j,w.ultra j,(w.ultra j).1,ht n j⟩
    obtain ⟨l,_,hl⟩ := h.lower (hr n)
    exact ⟨hL n j,((hp l).trans (base_lt_horizontalRow k n l)).trans_le hl⟩
  · intro n j hj
    have hu := (w.active _ hj).1
    have hi := isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ C) hu.strict_limit)
    exact hu.lower hc hg hi (w.trace.singular _ (w.owners (w.next j).1))
      (hr n) (base_lt_horizontalRow _ _) (ht n j)
  intro n j hj hlow
  have hi (p : Point δ × ℕ) : #(Point δ) < rowArray k p :=
    (hp p.1).trans (base_lt_horizontalRow k p.2 p.1)
  exact w.lift_test ha hw hG hj hlow n
    ((hG.readout_iff (rowArray_regular ha) (rowArray_progressive ha hp)
      hi (w.ultra j).1 (fun l => (l,n))).mp (ht n j)).1

end InfinitaryCombinatorics.PCF

/-!
# Turn every low inner positive reading back into a genuine original address
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}
  {L : ℕ → Point δ → Cardinal.{u}} {g : ℕ → Point δ → Point δ}
  {T : Set (Point δ)} {e f : ℕ → Point δ}
  {n a R : ℕ} {c b z : ℕ → Cardinal.{u}} {t : Point δ}

/-- On overflow use y merely as a location. The address identity is
required only for readings below μ. It will hold on a whole tail once
the actual sum has a low value. -/
structure RelayAddresses (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ))
    (y : Point δ → Point δ) (L : ℕ → Point δ → Cardinal.{u})
    (g : ℕ → Point δ → Point δ) : Prop where
  right : ∀ n j, y j ≤ g n j
  exact_at : ∀ n j, j ∈ E → L (n+1) j < μ →
    horizontalRow k (n+1) (g n j) = L (n+1) j ∧
      (j,n+1) ∈ G (horizontalRow k (n+1) (g n j))

theorem GapReadings.addresses (p : GapReadings k μ G E y V L)
    (w : OrderedGap k μ G C E d y q V) (hg : StrictMono k) :
    ∃ g, RelayAddresses k μ G E y L g := by
  classical
  have hex (n j) : ∃ s, y j ≤ s ∧ (j ∈ E → L (n+1) j < μ →
      horizontalRow k (n+1) s = L (n+1) j) := by
    by_cases h : j ∈ E ∧ L (n+1) j < μ
    · have hU := (w.active _ h.1).1
      obtain ⟨s,hs⟩ := w.trace.rows n _ h.2 ⟨V j,w.ultra j,fun hn =>
        ((w.ultra j).small_iff_not_eventually _).mp hn
          ((V j).eventually_mono hU.sites fun _ ht => ht.1),p.value (n+1) j⟩
      have hy := w.trace.singular _ (w.owners (w.next j).1)
      refine ⟨s,le_of_not_gt fun hs' => ?_,fun _ _ => hs⟩
      exact (finStep_lt (hg hs') hy (n+1)).not_ge ((p.above _ _ h.1).le.trans_eq hs.symm)
    exact ⟨y j,le_rfl,fun hj hl => (h ⟨hj,hl⟩).elim⟩
  choose g hright hval using hex
  refine ⟨g,hright,?_⟩
  intro n j hj hl
  have he := hval n j hj hl
  exact ⟨he,he.symm ▸ p.hit _ _ hj hl⟩

end InfinitaryCombinatorics.PCF

/-!
# Close the owner set under every chosen height before selecting the source
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}
  {L : ℕ → Point δ → Cardinal.{u}} {g : ℕ → Point δ → Point δ}
  {T : Set (Point δ)} {e f : ℕ → Point δ}
  {n a R : ℕ} {c b z : ℕ → Cardinal.{u}} {t : Point δ}

/-- One stationary set for every address. The heights are not
chosen after fixing the two consecutive owners. -/
theorem gap_closed_owners (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hs : PcfProject.Stationary E) (g : ℕ → Point δ → Point δ) :
    ∃ T ⊆ E, PcfProject.Stationary T ∧ ∀ t ∈ T, ∀ j < t, ∀ n, g n j < t := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose A hA hc using fun n => club_closed_below hd hu (g n)
  exact ⟨E ∩ ⋂ n, A n,inter_subset_left,stationary_inter_isClub hcf hs
    (IsClub.iInter hcf hω hA),fun t ht j hj n => hc n t (mem_iInter.mp ht.2 n) j hj⟩

theorem RelayAddresses.interleave (p : RelayAddresses k μ G E y L g)
    (w : OrderedGap k μ G C E d y q V)
    (h : ∀ t ∈ T, ∀ j < t, ∀ n, g n j < t)
    (hf : StrictMono f) (hs : ∀ m, f m ∈ T) (n m : ℕ) :
    f m < y (f m) ∧ y (f m) ≤ g n (f m) ∧ g n (f m) < f (m+1) :=
  ⟨(w.next _).2.1,p.right _ _,h _ (hs _) _ (hf (Nat.lt_succ_self m)) n⟩

end InfinitaryCombinatorics.PCF

/-!
# One Fréchet thinning synchronizes the entire true table and preserves the old owners
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}
  {L : ℕ → Point δ → Cardinal.{u}} {g : ℕ → Point δ → Point δ}
  {T : Set (Point δ)} {e f : ℕ → Point δ}
  {n a R : ℕ} {c b z : ℕ → Cardinal.{u}} {t : Point δ}

/-- A second Fréchet law on the owners reads all actual inner
lengths. On the right gaps the sum reads those same values
at the original heights. -/
structure RelayProducts (k : Point δ → Cardinal.{u})
    (V : Point δ → Ideal (Point δ)) (L : ℕ → Point δ → Cardinal.{u})
    (e f : ℕ → Point δ) (z : ℕ → Cardinal.{u}) : Prop where
  strict : StrictMono f
  sites : ∀ m, f m ∈ range e
  refinement : ((Ideal.finiteSet ℕ).pushforward e).Le ((Ideal.finiteSet ℕ).pushforward f)
  proper : (((Ideal.finiteSet ℕ).pushforward f).fubini V).IsProper
  inner : ∀ n, HasTrueCofinality
    (frame (L n) ((Ideal.finiteSet ℕ).pushforward f)) (length (z n))
  raw : ∀ n, HasTrueCofinality
    (frame (horizontalRow k n) (((Ideal.finiteSet ℕ).pushforward f).fubini V))
    (length (z n))

theorem GapReadings.products (p : GapReadings k μ G E y V L)
    (w : OrderedGap k μ G C E d y q V) (ha : ∀ j, ℵ₀ ≤ k j)
    (he : StrictMono e) (hs : ∀ m, e m ∈ E) :
    ∃ f z, RelayProducts k V L e f z := by
  obtain ⟨f,z,hf,hsite,hl,ht⟩ := thin_return_ladder he (A := L)
    (fun n j => (p.size n j).1) (fun n j => (p.size n j).2)
  have hj := Ideal.finiteSet_isProper.pushforward f
  have hh : ((Ideal.finiteSet ℕ).pushforward f).Eventually (· ∈ E) :=
    hl _ ((Ideal.finiteSet ℕ).eventually_of_forall hs)
  have hq := w.split hj hh
  refine ⟨f,z,hf,hsite,hl,hq.proper_flat,ht,?_⟩
  intro n
  have hr (j) := (p.size n j).1
  have hr' (j) : (horizontalRow k n j).IsRegular := rowArray_regular ha (j,n)
  obtain ⟨Φ,hΦ⟩ := hq.order hr hr' (fun j _ => p.value n j)
  exact (hΦ.tcf hj hq.proper_flat hr hr').mp (ht n)

end InfinitaryCombinatorics.PCF

/-!
# Recover the actual triple generator chain for every sub-ambient positive reading
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}
  {L : ℕ → Point δ → Cardinal.{u}} {g : ℕ → Point δ → Point δ}
  {T : Set (Point δ)} {e f : ℕ → Point δ}
  {n a R : ℕ} {c b z : ℕ → Cardinal.{u}} {t : Point δ}

theorem RelayProducts.inner_test (p : RelayProducts k V L e f z)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (n : ℕ) :
    ((Ideal.finiteSet ℕ).pushforward f).Eventually fun j =>
      (V j).Eventually fun l => (l,n) ∈ G (z n) := by
  have hi (x : Point δ × ℕ) : #(Point δ) < rowArray k x :=
    (hp x.1).trans (base_lt_horizontalRow k x.2 x.1)
  have hh := ((hG.readout_iff (rowArray_regular ha) (rowArray_progressive ha hp)
    hi p.proper (fun l => (l,n))).mp (p.raw n)).1
  exact (Ideal.fubini_eventually_iff _ _ _).mp hh

/-- Below μ, on all but finitely many owners the middle address
is genuine, captures the old one, and belongs to the generator
for the actual sum. -/
theorem RelayProducts.chain (p : RelayProducts k V L e f z)
    (w : OrderedGap k μ G C E d y q V)
    (hL : GapReadings k μ G E y V L)
    (hg : RelayAddresses k μ G E y L g) (he : ∀ m, e m ∈ E)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hz : z (n+1) < μ) :
    ((Ideal.finiteSet ℕ).pushforward f).Eventually fun j =>
      horizontalRow k (n+1) (g n j) = L (n+1) j ∧
      (j,n+1) ∈ G (horizontalRow k (n+1) (g n j)) ∧
      (g n j,n+1) ∈ G (z (n+1)) := by
  let J := (Ideal.finiteSet ℕ).pushforward f
  have hE : J.Eventually (· ∈ E) := p.refinement _ ((Ideal.finiteSet ℕ).eventually_of_forall he)
  apply J.eventually_mono (J.eventually_and hE (p.inner_test ha hp hG (n+1)))
  intro j hj
  have hv := w.ultra j
  have hl : L (n+1) j ≤ z (n+1) :=
    pairedRow_le_of_generator (h := fun _ => n) ha hp hG hv (hL.value (n+1) j) hj.2
  obtain ⟨hval,hh⟩ := hg.exact_at _ _ hj.1 (hl.trans_lt hz)
  refine ⟨hval,hh,?_⟩
  rw [← hG.closed _]
  change OnSupport (rowArray k) (G (z (n+1))) (horizontalRow k (n+1) (g n j))
  rw [hval]
  let a (l : Point δ) := (l,n+1)
  have hf (x : Point δ × ℕ) : #(Point δ) < rowArray k x :=
    (hp x.1).trans (base_lt_horizontalRow k x.2 x.1)
  have hu := hv.pushforward a
  exact ⟨_,hu,fun hn => (hu.small_iff_not_eventually _).mp hn hj.2,
    (readout_tcf_iff a (rowArray_regular ha) hf hv _).mpr (hL.value (n+1) j)⟩

end InfinitaryCombinatorics.PCF

/-!
# The interleaved original addresses themselves have the same true Fréchet reading
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}
  {L : ℕ → Point δ → Cardinal.{u}} {g : ℕ → Point δ → Point δ}
  {T : Set (Point δ)} {e f : ℕ → Point δ}
  {n a R : ℕ} {c b z : ℕ → Cardinal.{u}} {t : Point δ}

theorem RelayProducts.interleaved (p : RelayProducts k V L e f z)
    (w : OrderedGap k μ G C E d y q V)
    (hL : GapReadings k μ G E y V L)
    (hg : RelayAddresses k μ G E y L g) (he : ∀ m, e m ∈ E)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hz : z (n+1) < μ) :
    HasTrueCofinality (frame (horizontalRow k (n+1))
      ((Ideal.finiteSet ℕ).pushforward (g n ∘ f))) (length (z (n+1))) := by
  let J := (Ideal.finiteSet ℕ).pushforward f
  have hj := Ideal.finiteSet_isProper.pushforward f
  have hu (j) := (hL.size (n+1) j).1
  have hr (j) : (horizontalRow k (n+1) j).IsRegular := rowArray_regular ha (j,n+1)
  have ht := true_length_regular hu hj (p.inner (n+1))
  have heq : J.Eventually (fun j => L (n+1) j = horizontalRow k (n+1) (g n j)) :=
    J.eventually_mono (p.chain w hL hg he ha hp hG hz) fun _ h => h.1.symm
  have h := tcf_of_eventual_eq hu (fun j => hr (g n j)) hj ht heq (p.inner (n+1))
  exact tcf_pushforward_of_small_fibres (g n) (fun _ => rfl) hr
    (fun j => (mk_subtype_le (fun t => g n t = j)).trans_lt ((hp j).trans (base_lt_horizontalRow k (n+1) j)))
    hj ht h

end InfinitaryCombinatorics.PCF

/-!
# Same-cut comparison with all owner rows, plus exact displaced addresses
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}
  {L : ℕ → Point δ → Cardinal.{u}} {g : ℕ → Point δ → Point δ}
  {T : Set (Point δ)} {e f : ℕ → Point δ}
  {n a R : ℕ} {c b z : ℕ → Cardinal.{u}} {t : Point δ}

theorem RelayProducts.monotone (p : RelayProducts k V L e f z)
    (w : OrderedGap k μ G C E d y q V) (he : ∀ m, e m ∈ E)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G)
    (ht : HasTrueCofinality (frame (horizontalRow k n)
      ((Ideal.finiteSet ℕ).pushforward e)) (length ν)) :
    min ν μ ≤ z n := by
  let J := (Ideal.finiteSet ℕ).pushforward f
  have hj := Ideal.finiteSet_isProper.pushforward f
  have hE : J.Eventually (· ∈ E) := p.refinement _ ((Ideal.finiteSet ℕ).eventually_of_forall he)
  have hx := horizontalRow_extension ha (Ideal.finiteSet_isProper.pushforward e)
    hj p.refinement ht
  exact (w.ordered (r := fun _ => n) ha hp hw hG hj hE p.proper
    (fun _ h => h) hx).2.1 _ (p.raw n)

/-- Output at one original first-gap site. The table z is indexed
by the actual heights, not by the shortened late-row enumeration. -/
structure InterleavedReturn (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (T : Set (Point δ)) (i t : Point δ)
    (a R : ℕ) (V : Point δ → Ideal (Point δ)) (L : ℕ → Point δ → Cardinal.{u})
    (y : Point δ → Point δ) (g : ℕ → Point δ → Point δ)
    (e f : ℕ → Point δ) (c b z : ℕ → Cardinal.{u}) : Prop where
  start : SimultaneousFirstBlock k μ T i t a R e c b
  relay : RelayProducts k V L e f z
  owner : min (c 0) μ ≤ z 0
  positive : ∀ n, min (b n) μ ≤ z (n+1)
  late : ∀ n, finStep (k t) (a+n+1) ≤ z (a+n+1)
  terminal : horizontalRow k 0 t ≤ z 0
  between : ∀ n m, f m < y (f m) ∧ y (f m) ≤ g n (f m) ∧ g n (f m) < f (m+1)
  displaced : ∀ n, z (n+1) < μ →
    HasTrueCofinality (frame (horizontalRow k (n+1))
      ((Ideal.finiteSet ℕ).pushforward (g n ∘ f))) (length (z (n+1))) ∧
    ((Ideal.finiteSet ℕ).pushforward f).Eventually fun j =>
      horizontalRow k (n+1) (g n j) = L (n+1) j ∧
      (j,n+1) ∈ G (horizontalRow k (n+1) (g n j)) ∧
      (g n j,n+1) ∈ G (z (n+1))

theorem SimultaneousFirstBlock.relay (p : SimultaneousFirstBlock k μ T i t a R e c b)
    (w : OrderedGap k μ G C E d y q V)
    (hL : GapReadings k μ G E y V L) (hg : RelayAddresses k μ G E y L g)
    (he : T ⊆ E) (hcl : ∀ l ∈ T, ∀ j < l, ∀ n, g n j < l)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) (hμ : horizontalRow k 0 t < μ) :
    ∃ f z, InterleavedReturn k μ G T i t a R V L y g e f c b z := by
  have hE (m) := he (p.sites m).1
  obtain ⟨f,z,u⟩ := hL.products w ha p.increasing hE
  have hh := u.monotone (n := 0) (ν := c 0) w hE ha hp hw hG (p.actual 0)
  have hpos (n : ℕ) := u.monotone (n := n+1) (ν := b n) w hE ha hp hw hG
    (p.screen.actual n)
  have hs (m) : f m ∈ T := by
    obtain ⟨a,ha'⟩ := u.sites m
    exact ha' ▸ (p.sites a).1
  refine ⟨f,z,p,u,hh,hpos,?_,(le_min p.large hμ.le).trans hh,
    hg.interleave w hcl u.strict hs,?_⟩
  · intro n
    apply le_trans _ (hpos (a+n))
    rw [p.late_eq n]
    exact le_min (p.lower n)
      ((finStep_lt_omegaStep (k t) (a+n+1)).trans ((Order.lt_succ _).trans hμ)).le
  exact fun _ h => ⟨u.interleaved w hL hg hE ha hp hG h,u.chain w hL hg hE ha hp hG h⟩

end InfinitaryCombinatorics.PCF

/-!
# Stationarily many original first-gap ladders carrying the same forward relay
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}
  {L : ℕ → Point δ → Cardinal.{u}} {g : ℕ → Point δ → Point δ}
  {T : Set (Point δ)} {e f : ℕ → Point δ}
  {n a R : ℕ} {c b z : ℕ → Cardinal.{u}} {t : Point δ}

/-- The displaced addresses form a real ladder cofinal at the
same i. They need not lie in the owner's stationary source. -/
theorem InterleavedReturn.shifted_cut
    (p : InterleavedReturn k μ G T i t a R V L y g e f c b z) (n : ℕ) :
    StrictMono (g n ∘ f) ∧ (∀ m, g n (f m) < i) ∧
      ∀ l < i, ((Ideal.finiteSet ℕ).pushforward (g n ∘ f)).Eventually fun j => l < j := by
  have ht (m) := (p.between n m).1.trans_le (p.between n m).2.1
  refine ⟨strictMono_nat_of_lt_succ fun m => (p.between n m).2.2.trans (ht (m+1)),?_,?_⟩
  · intro m
    obtain ⟨r,hr⟩ := p.relay.sites (m+1)
    have h : f (m+1) < i := hr ▸ (show e r < i from (p.start.sites r).2)
    exact (p.between n m).2.2.trans h
  intro l hl
  have hm : (Ideal.finiteSet ℕ).Eventually fun m => l < f m :=
    p.relay.refinement _ (p.start.finalSeg l hl)
  exact (Ideal.finiteSet ℕ).eventually_mono hm fun m h => h.trans (ht m)

theorem FiniteRowClub.stationary_relay (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G)
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ C E d y q V L g T a R, C ⊆ S ∧ OrderedGap k μ G C E d y q V ∧
      GapReadings k μ G E y V L ∧ RelayAddresses k μ G E y L g ∧
      T ⊆ E ∧ PcfProject.Stationary T ∧
      PcfProject.Stationary {i ∈ StrictLimitPoints T | Order.cof (Iio i) = ℵ₀ ∧
        (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧ ∃ t e f c b z,
        horizontalRow k 0 t < μ ∧ InterleavedReturn k μ G T i t a R V L y g e f c b z} := by
  have ha (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨C,hC,E,d,y,q,V,w⟩ := hf.stationary_gap_relay hd hu hk hg hc hw hG hS
  obtain ⟨L,hL⟩ := w.readings ha hp hg hc hw hG
  obtain ⟨g,hg'⟩ := hL.addresses w hg
  obtain ⟨T,hT,hs,hcl⟩ := gap_closed_owners hd hu w.stationary g
  obtain ⟨a,R,hi⟩ := hf.stationary_first_block hm hd hu hk hb hg hc he hw hbad hs
  refine ⟨C,E,d,y,q,V,L,g,T,a,R,hC,w,hL,hg',hT,hs,PcfProject.stationary_mono ?_ hi⟩
  rintro i ⟨hi,hc',hsi,hci,t,e,c,b,ht,p⟩
  obtain ⟨f,z,hz⟩ := p.relay w hL hg' hT hcl ha hp hw hG ht
  exact ⟨hi,hc',hsi,hci,t,e,f,c,b,z,ht,hz⟩

end InfinitaryCombinatorics.PCF
