import InfinitaryCombinatorics.PCF.DoubleFloorReceiver

/-!
# Every true guarded projection has a countable cut between the two endpoints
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
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
  {y' : Point δ × ℕ → Point δ} {α β ρ : Point δ}
theorem GuardedNames.site_cut (hy : GuardedNames k B R i τ G W y')
    (h : GuardedEdge k B R i τ q G l Z) (hW : GuardedReadout k B R i q G W)
    (hm : LastFloorCut k μ B R i τ β)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hH : H.IsUltrafilterDual) (hs : H.Eventually (packetIndex G univ))
    (ha : ∀ ξ < k l, H.Eventually fun x => ξ < rowArray k x)
    (ht : HasTrueCofinality (frame (rowArray k) H) (length τ)) :
    ∃ α, CutLaw (floorImage k B R i) α (H.pushforward y') ∧
      TerminalDefect k μ (H.pushforward y') τ ∧ Order.cof (Iio α) = ℵ₀ ∧
      l ≤ α ∧ α ≤ β := by
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  let D := H.pushforward y'
  have hD := hH.pushforward y'
  have hv : TerminalDefect k μ D τ :=
    ⟨hm.bounded.1,hm.bounded.2,hy.transfer h hW h0 hp hH hs ht⟩
  have hlo : D.Eventually fun t => horizontalRow k 0 t < τ :=
    H.eventually_mono hs fun _ hx => (hy.realized _ hx).2.1
  obtain ⟨α,hα⟩ := terminal_fixed_cut hD h0 hg he hv hlo
  have hs' : D.Eventually (floorImage k B R i) :=
    H.eventually_mono hs fun _ hx => (hy.realized _ hx).1
  have hsite : D.Eventually (floorImage k B R i ∩ Iio α : Set (Point δ)) :=
    D.eventually_mono (D.eventually_and hs' hα.sites) fun _ hx => ⟨hx.1,hx.2.2⟩
  have hcount : D.Eventually (y' '' packetIndex G univ) :=
    H.eventually_mono hs fun _ hx => mem_image_of_mem y' hx
  refine ⟨α,⟨hD,hsite,hα.finalSeg⟩,hv,
    hα.countable_trace (h.labels.countable_packet.image y') hcount,?_,?_⟩
  · by_contra! hlt
    have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ _) hα.strict_limit)
    have hsing := hc.singular hg hlim hu (hk α)
    have hlow : H.Eventually fun x => horizontalRow k 0 (y' x) ≤ k α :=
      D.eventually_mono hsite fun t ht' =>
        Order.succ_le_of_lt (hα.terminal_gap hu hk hg hsing hv ht'.2)
    apply hH.1.not_eventually_false
    exact H.eventually_mono (H.eventually_and (H.eventually_and hs hlow) (ha _ (hg hlt)))
      fun _ hx => hx.2.not_ge ((hy.realized _ hx.1.1).2.2.1.trans hx.1.2)
  by_contra! hlt
  have hz : D.Eventually (floorImage k B R i ∩ Ici β : Set (Point δ)) :=
    D.eventually_mono (D.eventually_and hs' (hα.finalSeg _ hlt))
      fun _ hx => ⟨hx.1,hx.2.le⟩
  exact hm.full.inactive ⟨_,hD,fun hn => (hD.small_iff_not_eventually _).mp hn hz,hv.value⟩

end InfinitaryCombinatorics.PCF
