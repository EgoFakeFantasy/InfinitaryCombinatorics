import InfinitaryCombinatorics.PCF.OuterHatTests

/-!
# The prior-anchor pool is simultaneously high at the top for every true tail law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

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

end InfinitaryCombinatorics.PCF
