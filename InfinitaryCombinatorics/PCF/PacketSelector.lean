import InfinitaryCombinatorics.PCF.CoupledPacketCut

/-!
# When a single choice per height suffices

The condition tests every large set of heights before using the
horizontal ultrafilter. A finite union of graphs already suffices,
but a union of finite sections of unbounded size is not substituted.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ χ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}
  {R : Set ℕ} {D : Ideal ℕ} {W : Ideal (I × ℕ)}

/-- Projection on one prescribed graph at the same finite height.
The image ideal rather than a relabelling of the cardinal universe
lets the statement cover every universe. -/
theorem CoupledPacket.project (h : CoupledPacket k F p U D χ τ W)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (q : ℕ → I) (he : W.Eventually fun z => p z.1 z.2 = q z.2) :
    D.Eventually (fun n => q n ∈ F n) ∧
    D.Eventually (fun n => finStep (k (q n)) (n+1) < χ) ∧
    (∀ ξ < χ, D.Eventually fun n => ξ < finStep (k (q n)) (n+1)) ∧
    HasTrueCofinality (frame (rowArray k) (D.pushforward fun n => (q n,n+1))) (length τ) := by
  let f (z : I × ℕ) := packetCoord p z.1 z.2
  let g (n : ℕ) := (q n,n+1)
  have hd : W.pushforward f = D.pushforward g := by
    rw [← h.right]
    apply Ideal.ext
    intro A
    exact ⟨fun ha => W.subset_small (W.union_small ha he) (by
      intro z hz
      apply or_iff_not_imp_right.mpr
      intro hn
      change A (p z.1 z.2,z.2+1)
      rw [not_not.mp hn]
      exact hz),fun ha => W.subset_small (W.union_small ha he) (by
      intro z hz
      apply or_iff_not_imp_right.mpr
      intro hn
      change A (q z.2,z.2+1)
      rw [← not_not.mp hn]
      exact hz)⟩
  have transfer (P : I → ℕ → Prop) (hf : W.Eventually fun z => P (p z.1 z.2) z.2) :
      D.Eventually fun n => P (q n) n := by
    rw [← h.right]
    exact W.eventually_mono (W.eventually_and he hf) fun z hz =>
      (show P (q z.2) z.2 from hz.1 ▸ hz.2)
  refine ⟨transfer (fun i n => i ∈ F n) h.entry,
    transfer (fun i n => finStep (k i) (n+1) < χ) h.upper,
    fun ξ hξ => transfer (fun i n => ξ < finStep (k i) (n+1)) (h.lower ξ hξ),?_⟩
  have hr := rowArray_regular hk
  have hpr := rowArray_progressive hk hp
  obtain ⟨ν,hν,ht⟩ := ultra_tcf_indexed (fun z => hr (f z)) h.ultra
  have heq : ν = τ := unique_tcf _ ht h.target
  rw [← hd]
  exact tcf_pushforward_of_small_fibres f (fun _ => rfl) hr
    (fun x => (mk_set_le {z | f z = x}).trans_lt (hpr x)) h.ultra.1 (heq ▸ hν) h.target

/-- Graph selection for some joint witness is exactly recurrence
of a finite union of graphs. All joint data, including the two
true cofinalities, remain attached to the selected witness. -/
theorem UniformPacketCut.selector_iff (h : UniformPacketCut k p U R χ)
    (hm : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hd : D.IsUltrafilterDual) (he : D.Eventually R) :
    (∃ W, CoupledPacket k F p U D χ τ W ∧
      ∃ q : ℕ → I, W.Eventually fun z => p z.1 z.2 = q z.2) ↔
    ∃ s : Finset (ℕ → I), RecurrentAlong U D fun i n =>
      finStep (k (p i n)) (n+1) < χ ∧ ∃ q ∈ s, p i n = q n := by
  classical
  constructor
  · rintro ⟨W,hj,q,hq⟩
    refine ⟨{q},hj.toSlalomCoupling.recurrent ?_⟩
    exact W.eventually_mono (W.eventually_and hj.upper hq) fun _ hz =>
      ⟨hz.1,q,Finset.mem_singleton_self q,hz.2⟩
  rintro ⟨s,hs⟩
  obtain ⟨W,hj,hz⟩ := (recurrentAlong_iff hu hd).mp hs
  refine ⟨W,h.coupled hm hk hp hw hB hu hc ht he hj (W.eventually_mono hz fun _ hx => hx.1),?_⟩
  by_contra hn
  have hsm := (W.finset_small_iff s (fun q z => p z.1 z.2 = q z.2)).mpr
    (fun q _ => (hj.ultra.small_iff_not_eventually _).mpr fun heq => hn ⟨q,heq⟩)
  exact (hj.ultra.small_iff_not_eventually _).mp hsm
    (W.eventually_mono hz fun _ hx => hx.2)

end InfinitaryCombinatorics.PCF
