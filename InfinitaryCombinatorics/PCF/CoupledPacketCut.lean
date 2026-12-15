import InfinitaryCombinatorics.PCF.CoupledCofinalities

/-!
# Couple a prescribed horizontal witness with a prescribed height law

Each height ultrafilter is chosen *after* the cut. No countable
completeness of the horizontal witness is assumed. The joint witness
need not be a product of its two projections.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ χ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}
  {R : Set ℕ} {D : Ideal ℕ} {W : Ideal (I × ℕ)}

theorem RecurrentPacket.along (h : RecurrentPacket k p U R χ)
    (hd : D.IsProper) (he : D.Eventually R) (htail : ∀ m, D.Eventually fun n => m ≤ n) :
    RecurrentAlong U D fun i n => finStep (k (p i n)) (n+1) < χ := by
  intro S hS
  have hs : IsCofinal (S ∩ R) := by
    intro m
    by_contra hn
    exact hd.not_eventually_of_forall_not (fun n h => hn ⟨n,h⟩)
      (D.eventually_and (D.eventually_and hS he) (htail m))
  apply U.eventually_mono (h.2 _ inter_subset_right hs)
  intro i hi m
  obtain ⟨n,⟨⟨hn,_⟩,hl⟩,hm⟩ := hi m
  exact ⟨n,⟨hn,hl⟩,hm⟩

/-- The replacement coordinates approach the cut from below,
and the two actual (not iterated) products share a tcf. -/
structure CoupledPacket (k : I → Cardinal.{u}) (F : ℕ → Set I) (p : I → ℕ → I)
    (U : Ideal I) (D : Ideal ℕ) (χ τ : Cardinal.{u}) (W : Ideal (I × ℕ)) : Prop
    extends SlalomCoupling U D W where
  entry : W.Eventually fun z => p z.1 z.2 ∈ F z.2
  upper : W.Eventually fun z => finStep (k (p z.1 z.2)) (z.2+1) < χ
  lower : ∀ ξ < χ, W.Eventually fun z => ξ < finStep (k (p z.1 z.2)) (z.2+1)
  source : HasTrueCofinality (frame (fun z => finStep (k z.1) (z.2+1)) W) (length τ)
  target : HasTrueCofinality (frame (fun z => finStep (k (p z.1 z.2)) (z.2+1)) W) (length τ)

theorem UniformPacketCut.coupled (h : UniformPacketCut k p U R χ)
    (hm : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (he : D.Eventually R) (hj : SlalomCoupling U D W)
    (hl : W.Eventually fun z => finStep (k (p z.1 z.2)) (z.2+1) < χ) :
    CoupledPacket k F p U D χ τ W := by
  obtain ⟨h1,h2⟩ := hm.coupled_tcf hk hp hw hB hu hc ht hj
  refine ⟨hj,?_,hl,fun ξ hξ => ?_,h1,h2⟩
  · apply hj.slalom (P := fun i n => p i n ∈ F n)
    apply U.eventually_mono (hm.eventually hk hp hB hu hc ht)
    rintro i ⟨m,hm'⟩
    exact ⟨m,fun n hn => (hm' n hn).1⟩
  have hlow := hj.slalom (P := fun i n => n ∈ R → ξ < rowArray k (packetCoord p i n))
    (h.2 ξ hξ)
  rw [← hj.right] at he
  exact W.eventually_mono (W.eventually_and hlow he) fun _ hz => hz.1 hz.2

theorem UniformPacketCut.exists_coupled (h : UniformPacketCut k p U R χ)
    (hm : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hd : D.IsUltrafilterDual) (he : D.Eventually R)
    (htail : ∀ m, D.Eventually fun n => m ≤ n) :
    ∃ W, CoupledPacket k F p U D χ τ W := by
  obtain ⟨W,hj,hl⟩ := (recurrentAlong_iff hu hd).mp (h.1.along hd.1 he htail)
  exact ⟨W,h.coupled hm hk hp hw hB hu hc ht he hj hl⟩

variable [LinearOrder I]

/-- In the coupling, neither site is enlarged by changing the height:
the replacement is weakly to the right at the same finite step. -/
theorem CoupledPacket.ordered (h : CoupledPacket k F p U D χ τ W)
    (hm : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) (hg : StrictMono k)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ)) :
    W.Eventually fun z => z.1 ≤ p z.1 z.2 := by
  apply h.toSlalomCoupling.slalom (P := fun i n => i ≤ p i n)
  apply U.eventually_mono (hm.eventually hk hp hB hu hc ht)
  rintro i ⟨m,hm'⟩
  refine ⟨m,fun n hn => ?_⟩
  have ho : OnSupport (rowArray k) (B (rowArray k (packetCoord p i n))) (finStep (k i) (n+1)) :=
    subset_pcfClosure (rowArray_regular hk) _ (hm' n hn).2.2
  have hi : finStep (k i) (n+1) ≤ finStep (k (p i n)) (n+1) :=
    Order.lt_succ_iff.mp ((below_iff_onSupport (rowArray_regular hk)).mp
      (hB.generates _).small _ ho)
  exact hg.le_iff_le.mp ((finStep_strictMono_base _).le_iff_le.mp hi)

end InfinitaryCombinatorics.PCF
