import InfinitaryCombinatorics.PCF.PacketSelector

/-!
# The alternative to a selector over the prescribed height ultrafilter

Failure of a suitable graph forces escape from every prescribed
bounded list on a large set of heights. This is a statement before
choosing any particular coupling.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ χ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}
  {R : Set ℕ} {D : Ideal ℕ}

/-- The avoidance is uniform in every fixed finite list. The
cutoff may depend on the horizontal site. -/
def SelectorEscape (k : I → Cardinal.{u}) (p : I → ℕ → I) (U : Ideal I)
    (D : Ideal ℕ) (χ : Cardinal.{u}) : Prop :=
  ∀ s : Finset (ℕ → I), ∃ S : Set ℕ, D.Eventually S ∧ U.Eventually fun i =>
    ∃ m : ℕ, ∀ n ≥ m, n ∈ S → finStep (k (p i n)) (n+1) < χ →
      ∀ q ∈ s, p i n ≠ q n

theorem selectorEscape_iff (hu : U.IsUltrafilterDual) :
    SelectorEscape k p U D χ ↔ ¬ ∃ s : Finset (ℕ → I),
      RecurrentAlong U D fun i n =>
        finStep (k (p i n)) (n+1) < χ ∧ ∃ q ∈ s, p i n = q n := by
  constructor
  · rintro h ⟨s,hs⟩
    obtain ⟨S,hS,he⟩ := h s
    apply hu.1.not_eventually_false
    apply U.eventually_mono (U.eventually_and he (hs S hS))
    rintro i ⟨⟨m,hm⟩,hi⟩
    obtain ⟨n,⟨hn,hl,q,hq,heq⟩,ht⟩ := hi m
    exact hm _ ht hn hl q hq heq
  intro h s
  have hn : ¬ RecurrentAlong U D (fun i n =>
      finStep (k (p i n)) (n+1) < χ ∧ ∃ q ∈ s, p i n = q n) := fun hf => h ⟨s,hf⟩
  unfold RecurrentAlong at hn
  push Not at hn
  obtain ⟨S,hS,he⟩ := hn
  refine ⟨S,hS,U.subset_small ((hu.small_iff_not_eventually _).mpr he) ?_⟩
  intro i hi m
  by_contra hc
  exact hi ⟨m,fun n hl hn hk q hq heq => hc ⟨n,⟨hn,hk,q,hq,heq⟩,hl⟩⟩

/-- Bounded width on a large set precludes escape. We formulate
the width by an explicit finite list covering the packet there. -/
theorem SelectorEscape.not_covered (h : SelectorEscape k p U D χ)
    {W : Ideal (I × ℕ)} (hj : CoupledPacket k F p U D χ τ W)
    (s : Finset (ℕ → I)) :
    ¬ D.Eventually (fun n => ∀ j ∈ F n, ∃ q ∈ s, j = q n) := by
  intro hs
  apply (selectorEscape_iff (hj.left ▸ hj.ultra.pushforward Prod.fst)).mp h
  refine ⟨s,hj.toSlalomCoupling.recurrent ?_⟩
  rw [← hj.right] at hs
  exact W.eventually_mono (W.eventually_and hj.upper (W.eventually_and hj.entry hs))
    fun z hz => ⟨hz.1,hz.2.2 _ hz.2.1⟩

/-- Either the two prescribed marginal laws allow a genuine
single choice, or every bounded list has a uniform avoidance
witness. The projected product is still read over the original
ultrafilter on heights. -/
theorem UniformPacketCut.project_or_escape (h : UniformPacketCut k p U R χ)
    (hm : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hd : D.IsUltrafilterDual) (he : D.Eventually R) :
    (∃ W, CoupledPacket k F p U D χ τ W ∧ ∃ q : ℕ → I,
      W.Eventually (fun z => p z.1 z.2 = q z.2) ∧
      D.Eventually (fun n => q n ∈ F n) ∧
      D.Eventually (fun n => finStep (k (q n)) (n+1) < χ) ∧
      (∀ ξ < χ, D.Eventually fun n => ξ < finStep (k (q n)) (n+1)) ∧
      HasTrueCofinality (frame (rowArray k) (D.pushforward fun n => (q n,n+1))) (length τ)) ∨
    SelectorEscape k p U D χ := by
  by_cases ha : SelectorEscape k p U D χ
  · exact Or.inr ha
  obtain ⟨W,hj,q,hq⟩ := (h.selector_iff hm hk hp hw hB hu hc ht hd he).mpr
    (not_not.mp (mt (selectorEscape_iff hu).mpr ha))
  exact Or.inl ⟨W,hj,q,hq,hj.project hk hp q hq⟩

end InfinitaryCombinatorics.PCF
