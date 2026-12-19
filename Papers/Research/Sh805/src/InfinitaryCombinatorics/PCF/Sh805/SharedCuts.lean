import InfinitaryCombinatorics.PCF.Sh805.StrictLadders
import InfinitaryCombinatorics.PCF.Sh805.TrimmedLeaves

/-!
# Two stationary choices of witnesses under failure

The two conclusions share a generator system and a plateau. Their
stationary sets of cuts need not coincide.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section OuterLeafLadder

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {D : Set (Point δ)} {d N : ℕ}

theorem StrictBlockLadder.without_first (w : StrictBlockLadder k E i a f c) :
    i ∈ StrictLimitPoints (range (fun s => f (s+1))) := by
  refine ⟨⟨f 0,(w.sites 0).2⟩,fun l hl => ?_⟩
  have h := w.finalSeg l hl
  have he : ∃ n, l < f n := by
    by_contra! h'
    exact (Ideal.finiteSet_isProper (I := ℕ)).not_eventually_of_forall_not
      (fun n hlt => (h' n).not_gt hlt) h
  obtain ⟨n,hn⟩ := he
  exact ⟨f (n+1),mem_range_self n,hn.trans (w.increasing (Nat.lt_succ_self n)),
    (w.sites (n+1)).2⟩

theorem StrictBlockLadder.all_range (w : StrictBlockLadder k E i a f c)
    (hu : CutLaw (range (fun s => f (s+1))) i U) :
    ∃ τ, FullRowsOn k U i a τ := by
  have hl : ((Ideal.finiteSet ℕ).pushforward f).Le U := by
    intro A hA
    have h' : U.Eventually fun j => ¬ A j := by
      apply hu.eventually_off_finite
      refine ((show {s | A (f s)}.Finite from hA).image f).subset ?_
      rintro _ ⟨⟨s,rfl⟩,hs⟩
      exact ⟨s+1,not_not.mp hs,rfl⟩
    exact U.subset_small h' fun _ h => not_not.mpr h
  refine ⟨c 0,w.stable _ hu.ultra hl 0,w.higher,fun n hn => ?_⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨c (s+1),(w.late s).2,w.stable _ hu.ultra hl (s+1),(w.late s).1⟩

theorem StrictBlockLadder.avoids (w : StrictBlockLadder k E i a f c)
    (h : CutRowData k μ G C) (hn : a ≤ n) (hn' : 0 < n) :
    ∃ N, ∀ s > N, (f s,n+1) ∉ G (horizontalRow k 0 i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  let J := (Ideal.finiteSet ℕ).pushforward f
  have he : J.Eventually fun j => (j,a+r+1) ∉ G (horizontalRow k 0 i) := by
    by_contra hm
    obtain ⟨V,hV,hle,hg⟩ := (SetIdeal.positive_iff_ultra J
      {l | (l,a+r+1) ∈ G (horizontalRow k 0 i)}).mp
        (fun hsmall => hm (J.subset_small hsmall fun _ => not_not.mp))
    have hb := pairedRow_le_of_generator (h := fun _ => a+r) h.aleph h.size h.system
      hV (w.stable _ hV hle (r+1)) hg
    have hgt : horizontalRow k 0 i < finStep (omegaStep (k i)) (a+r+1) :=
      finStep_strictMono _ (Nat.succ_lt_succ hn')
    exact hgt.not_ge ((w.late r).1.trans hb)
  have hx : {s | ¬(f s,a+r+1) ∉ G (horizontalRow k 0 i)}.Finite := he
  obtain ⟨N,hN⟩ := hx.bddAbove
  exact ⟨N,fun s hs h' => hs.not_ge (hN (a := s) (not_not.mpr h'))⟩

end OuterLeafLadder

section OuterHatTests

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {D : Set (Point δ)} {d N : ℕ}

/-- The test for a fixed n can be imposed on every inner ladder. The
index s is a genuine incident edge of the previously selected ladder f. -/
def priorHatTest (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (i : Point δ) (f : ℕ → Point δ) (n : ℕ) (l : Point δ) : Prop :=
  ∃ s, f s < l ∧ l < f (s+1) ∧
    ((f s,n+1) ∉ G (horizontalRow k 0 i) → (l,n+1) ∉ G (horizontalRow k 0 i))

theorem StrictBlockLadder.prior_pool (w : StrictBlockLadder k (E ∩ D) i a f c)
    (hc : ∀ j ∈ E, Order.cof (Iio j) = ℵ₀)
    (hb : horizontalRow k 0 i < μ)
    (ha : ∀ j ∈ D, ∀ l ∈ E ∩ D, l < j → ∃ K, CutLaw E j K ∧ RowAnchor μ G l K) :
    ∃ X ⊆ E, X.Countable ∧ range (fun s => f (s+1)) ⊆ StrictLimitPoints X ∧
      ∀ n, {l ∈ X | ¬ priorHatTest k G i f n l}.Finite := by
  let T := range (fun s => f (s+1))
  have aux (j) (hj : j ∈ T) : Order.cof (Iio j) = ℵ₀ ∧
      ∃ K, CutLaw E j K ∧ ∀ t : ULift.{u} ℕ, K.Eventually (priorHatTest k G i f t.down) := by
    obtain ⟨s,rfl⟩ := hj
    have hs := w.increasing (Nat.lt_succ_self s)
    obtain ⟨K,hK,hr⟩ := ha _ (w.sites (s+1)).1.2 _ (w.sites s).1 hs
    refine ⟨hc _ (w.sites (s+1)).1.1,K,hK,fun t => ?_⟩
    have hh : K.Eventually fun l => (f s,t.down+1) ∉ G (horizontalRow k 0 i) →
        (l,t.down+1) ∉ G (horizontalRow k 0 i) := by
      by_cases h' : (f s,t.down+1) ∈ G (horizontalRow k 0 i)
      · exact K.eventually_of_forall fun _ h'' => False.elim (h'' h')
      have he := (hK.ultra.eventually_or_eventually_not
        (fun l => (l,t.down+1) ∈ G (horizontalRow k 0 i))).resolve_left
        (fun hp => h' (hr _ _ hb hp))
      exact K.eventually_mono he fun _ hh' _ => hh'
    exact K.eventually_mono (K.eventually_and (hK.finalSeg _ hs)
      (K.eventually_and hK.sites hh)) fun _ hp => ⟨s,hp.1,hp.2.1.2,hp.2.2⟩
  obtain ⟨X,hX,hc',ht,he⟩ := shared_cut_selection (range_nonempty _)
    (countable_range _) (fun t : ULift.{u} ℕ => priorHatTest k G i f t.down) aux
  exact ⟨X,hX,hc',ht,fun n => he ⟨n⟩⟩

end OuterHatTests

section OuterLeafPool

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {D : Set (Point δ)} {d N : ℕ}

theorem StrictBlockLadder.outer_pool (w : StrictBlockLadder k (E ∩ D) i a f c)
    (h : CutRowData k μ G C) (hp : TracePlateau k μ G E d)
    (hd : δ.IsRegular) (hc : ∀ j ∈ E, Order.cof (Iio j) = ℵ₀)
    (hi : Order.cof (Iio i) = ℵ₀) (hD : IsClub D)
    (ha : ∀ j ∈ D, ∀ l ∈ E ∩ D, l < j → ∃ K, CutLaw E j K ∧ RowAnchor μ G l K) :
    ∃ X ⊆ E, X.Countable ∧ range (fun s => f (s+1)) ⊆ StrictLimitPoints X ∧
      ∃ N ≥ a, ∀ U, CutLaw X i U → ∃ τ, FullRowsOn k U i N τ := by
  have ht := w.without_first
  obtain ⟨V,hV⟩ := prefix_cut_exists ht
  obtain ⟨τ,hτ,ht',_⟩ := w.all_range hV
  have hsub : range (fun s => f (s+1)) ⊆ E ∩ D := by
    rintro _ ⟨s,rfl⟩
    exact (w.sites (s+1)).1
  have hiD := strictLimitPoints_subset_of_dirSupClosed hD.dirSupClosed
    (strictLimitPoints_mono (hsub.trans inter_subset_right) ht)
  obtain ⟨p,hp',hpi,ho⟩ := missing_anchor_of_jump h.aleph h.size h.system
    (hV.enlarge hsub) hτ ((finStep_lt_omegaStep (omegaStep (k i)) 1).trans ht')
  obtain ⟨m,hm,hj⟩ := hp.common_floor h hd hi ho (ha _ hiD _ hp' hpi) hpi
  obtain ⟨X,hX,hs,hx,he⟩ := w.prior_pool hc (h.singular.isSuccLimit.succ_lt hj.below) ha
  let N := max m (a+1)
  refine ⟨X,hX,hs,hx,N,(Nat.le_succ a).trans (le_max_right _ _),fun U hu => ?_⟩
  have hu' : SharedCutAnchor k μ G E p i N :=
    { hj with
      avoid := fun n hn => hj.avoid n ((le_max_left _ _).trans hn)
      own := fun n hn => hj.own n ((le_max_left _ _).trans hn) }
  apply hu'.values h hp (hm.trans (le_max_left _ _)) hX hu
  intro n hn
  have hna : a < n := lt_of_lt_of_le (Nat.lt_succ_self a) ((le_max_right _ _).trans hn)
  obtain ⟨M,hM⟩ := w.avoids h hna.le ((Nat.zero_le a).trans_lt hna)
  have he' : U.Eventually (priorHatTest k G i f n) := hu.eventually_off_finite (he n)
  refine U.eventually_mono (U.eventually_and (hu.finalSeg (f (M+1)) (w.sites (M+1)).2) he') ?_
  rintro l ⟨hMl,s,_,hl,ho'⟩
  have hMs : M < s := Nat.le_of_lt_succ (w.increasing.lt_iff_lt.mp (hMl.trans hl))
  exact ho' (hM _ hMs)

end OuterLeafPool

section OuterLeafRows

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {D : Set (Point δ)} {d N : ℕ}

def SharedOuterLeaves (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ))
    (i : Point δ) (a R : ℕ) : Prop :=
  ∃ T X Y e x q L b c z,
    SharedCutWitness k G E T X Y i a R e x q L b c z ∧
      T ⊆ E ∧
      (∀ U, CutLaw T i U → ∃ τ, FullRowsOn k U i a τ) ∧
      FullRowsOn k ((Ideal.finiteSet ℕ).pushforward e) i a (b 0) ∧
      FullRowsOn k (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)) i a (c 0)

theorem StrictBlockLadder.outer_leaves (w : StrictBlockLadder k (E ∩ D) i a f c)
    (h : CutRowData k μ G C) (hp : TracePlateau k μ G E d)
    (hd : δ.IsRegular) (hc : ∀ j ∈ E, Order.cof (Iio j) = ℵ₀)
    (hi : Order.cof (Iio i) = ℵ₀) (hD : IsClub D)
    (ha : ∀ j ∈ D, ∀ l ∈ E ∩ D, l < j → ∃ K, CutLaw E j K ∧ RowAnchor μ G l K) :
    ∃ N R, SharedOuterLeaves k G E i N R := by
  obtain ⟨X,hX,hc',ht,N,hN,hv⟩ := w.outer_pool h hp hd hc hi hD ha
  let T := range (fun s => f (s+1))
  have hT : T ⊆ E := by
    rintro _ ⟨s,rfl⟩
    exact (w.sites (s+1)).1.1
  obtain ⟨e,x,q,L,b,c',z,p⟩ := double_row_choices h w.without_first hi ht
    (fun _ hj => hc _ (hT hj)) (firstHatTest k G i)
  obtain ⟨Y,v⟩ := p.trim
  obtain ⟨R,hR⟩ := v.omit h hv
  have h' : SharedCutWitness k G E T X Y i N R e x q L b c' z :=
    ⟨p,hX,hc',hv,v,hR,fun _ hl => hp.singular _ (hX (v.pool hl))⟩
  have htop (U) (hu : CutLaw T i U) : ∃ τ, FullRowsOn k U i N τ := by
    obtain ⟨τ,hτ,hl,hs⟩ := w.all_range hu
    exact ⟨τ,hτ,hl,fun n hn => hs n (hN.trans hn)⟩
  refine ⟨N,R,T,X,Y,e,x,q,L,b,c',z,h',hT,htop,?_,
    h'.high h.aleph (p.products h.aleph).proper (fun _ h₀ => h₀)⟩
  apply all_tail_to_frechet (c := b) htop h.aleph
    (Ideal.finiteSet_isProper.pushforward _) _ p.direct
  exact fun _ hU hl => ⟨hU,hl _ ((Ideal.finiteSet ℕ).eventually_of_forall p.outer),
    fun l hlt => hl _ (p.cofinal l hlt)⟩

end OuterLeafRows

section OuterLeafStation

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {D : Set (Point δ)} {d N : ℕ}

theorem TracePlateau.outer_stationary (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ i ∈ E, Order.cof (Iio i) = ℵ₀) (hf : FiniteRowClub k μ)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hbad : ¬ OmegaOneClub k μ) :
    ∃ a R, PcfProject.Stationary {i ∈ StrictLimitPoints E |
      Order.cof (Iio i) = ℵ₀ ∧ SharedOuterLeaves k G E i a R} := by
  classical
  let _ := Cardinal.noMaxOrder hd.aleph0_le
  let _ := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne h.uncountable.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr h.uncountable : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  obtain ⟨D,hD,ha⟩ := row_anchor_club hd h.uncountable h.large h.system q.stationary q.rows
  obtain ⟨m,hS⟩ := hf.stationary_strict_ladders h.singular hd h.uncountable h.large h.below
    h.strict h.continuous he h.vertical hbad (stationary_inter_isClub hcf q.stationary hD)
  let S := {i ∈ StrictLimitPoints (E ∩ D) | Order.cof (Iio i) = ℵ₀ ∧
    (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧ ∃ f c, StrictBlockLadder k (E ∩ D) i m f c}
  have aux (i) (hi : i ∈ S) : ∃ a R, SharedOuterLeaves k G E i a R := by
    obtain ⟨_,hci,_,_,f,c,p⟩ := hi
    exact p.outer_leaves h q hd hc hci hD ha
  choose! g r hr using aux
  obtain ⟨a,A,hA,hsA,heA⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hS
  obtain ⟨R,B,hB,hsB,heB⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω r hsA
  refine ⟨a,R,PcfProject.stationary_mono ?_ hsB⟩
  intro i hi
  have ht : i ∈ S := hA (hB hi)
  refine ⟨strictLimitPoints_mono inter_subset_left ht.1,ht.2.1,?_⟩
  rw [← show g i = a from heA (hB hi),← show r i = R from heB hi]
  exact hr i ht

end OuterLeafStation

section SharedCutFlattening

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {D : Set (Point δ)} {d N : ℕ}

/-- Both statements use one trace plateau and one generator system.
Their two stationary sets of cuts, supports, ladders, lengths and
cutoffs are not identified. The second choice need not be high
at the intermediate stations. -/
theorem FiniteRowClub.stationary_double_alternatives (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) :
    ∃ C E G, CutRowData k μ G C ∧ PcfProject.Stationary E ∧
      (∀ i ∈ E, (k i).IsSingular ∧ Order.cof (Iio i) = ℵ₀) ∧
      (∃ a H R, PcfProject.Stationary H ∧ SharedCutFamily k E H a ∧
         PcfProject.Stationary {i ∈ H ∩ StrictLimitPoints H |
           Order.cof (Iio i) = ℵ₀ ∧ SharedHighLeaves k G E H i a R}) ∧
      (∃ a R, PcfProject.Stationary {i ∈ StrictLimitPoints E |
        Order.cof (Iio i) = ℵ₀ ∧ SharedOuterLeaves k G E i a R}) := by
  have hS : PcfProject.Stationary (univ : Set (Point δ)) := by
    intro A hA
    obtain ⟨j,hj,_⟩ := hA.isCofinal (point_nonempty hd).some
    exact ⟨j,trivial,hj⟩
  obtain ⟨C,_,_,G,_,_,_,L⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := L.cutRowData hm hu hk hb hg hc hw
  obtain ⟨_,h₀⟩ := hf.stationary_strict_ladders hm hd hu hk hb hg hc he hw hbad hS
  obtain ⟨E,hE,d,Q⟩ := hf.trace_plateau hd hu hk hg hc hw h.system h₀
  have hcf : ∀ i ∈ E, Order.cof (Iio i) = ℵ₀ := fun _ hi => (hE hi).2.1
  obtain ⟨a,H,hH,_,hc',w⟩ := Q.shared_family h hd L.ambient hf he hbad
  obtain ⟨R,hR⟩ := w.stationary_leaves h hd Q.singular hH hc'
  exact ⟨C,E,_,h,Q.stationary,fun i hi => ⟨Q.singular i hi,hcf i hi⟩,
    ⟨a,H,R,hH,w,hR⟩,Q.outer_stationary h hd hcf hf he hbad⟩

end SharedCutFlattening

end InfinitaryCombinatorics.PCF
