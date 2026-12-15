import InfinitaryCombinatorics.PCF.GraphGeneratorTransfer
import InfinitaryCombinatorics.PCF.PacketGraphClub

/-!
# One height at each original site

The horizontal witness may change, but all three products use the
same new ultrafilter. In particular, this is not merely a graph
contained in the set of pairs with no control of its cofinality.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U W : Ideal I}
  {H : I → Set ℕ} {g : I → ℕ}

/-- The original ω+1 column, the selected finite row and its packet
replacement all realize τ at the same W. -/
structure SinglePacketGraph (k : I → Cardinal.{u}) (F : ℕ → Set I) (p : I → ℕ → I)
    (W : Ideal I) (H : I → Set ℕ) (τ : Cardinal.{u}) (g : I → ℕ) : Prop where
  ultra : W.IsUltrafilterDual
  entry : W.Eventually fun i => g i ∈ H i ∧ p i (g i) ∈ F (g i)
  original : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) W) (length τ)
  source : HasTrueCofinality (frame (fun i => finStep (k i) (g i + 1)) W) (length τ)
  replacement : HasTrueCofinality
    (frame (fun i => finStep (k (p i (g i))) (g i + 1)) W) (length τ)

/-- This one graph cannot be bounded in the selected ultrafilter. -/
theorem SinglePacketGraph.diverges (hs : SinglePacketGraph k F p W H τ g)
    (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) (m : ℕ) :
    W.Eventually fun i => m ≤ g i := by
  let q (i) := packetCoord p i (g i)
  let T := packetIndex F (Iio m)
  have hfin : T.Finite :=
    (finite_lt_nat m).biUnion (fun n _ => (h.finite n).image (fun j => (j,n+1)))
  have hv := hs.ultra.pushforward q
  have hr := rowArray_regular hk
  have ht : τ.IsRegular := by
    obtain ⟨ν,hν,hc⟩ := ultra_tcf_indexed (fun i => hr (q i)) hs.ultra
    exact unique_tcf _ hc hs.replacement ▸ hν
  have hf (z) : #{i | q i = z} < rowArray k z := by
    apply (mk_set_le _).trans_lt
    rcases z with ⟨i,_|n⟩
    · exact (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp i).trans (lt_finStep_succ _ n)
  have hc := tcf_pushforward_of_small_fibres q (fun _ => rfl) hr hf hs.ultra.1 ht hs.replacement
  by_contra hn
  have hl : W.Eventually fun i => g i < m :=
    W.subset_small ((hs.ultra.small_or_compl_small _).resolve_right hn)
      fun _ h => le_of_not_gt h
  have he : (W.pushforward q).Eventually T := W.eventually_mono
    (W.eventually_and hs.entry hl) fun i hi => mem_iUnion₂.mpr ⟨g i,hi.2,_,hi.1.2,rfl⟩
  have ho : OnSupport (rowArray k) T τ :=
    ⟨_,hv,fun h' => hv.not_small_and_compl_small _ ⟨h',he⟩,hc⟩
  letI := hfin.to_subtype
  obtain ⟨⟨z,hz⟩,hz'⟩ := (finite_possible_iff _ (fun z : T => hr z.val) _).mp
    ((possible_restrict_iff hr T).mpr ho)
  obtain ⟨n,_,j,hj,rfl⟩ := mem_iUnion₂.mp hz
  exact (h.label n j hj).2.1.ne hz'

/-- Even after a prescribed horizontal localization and arbitrary
site-dependent cofinal thinnings, one graph suffices if the actual
witness can be reselected within that localization. -/
theorem FinitePacketMap.single_graph (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hn : τ ∉ range (fun i => Order.succ (omegaStep (k i))))
    {Z : Set I} (hz : U.Eventually Z) (hh : U.Eventually fun i => IsCofinal (H i)) :
    ∃ (g : I → ℕ) (W : Ideal I), W.Eventually (C ∩ Z : Set I) ∧
      SinglePacketGraph k F p W H τ g := by
  classical
  let r (i : I) (n : ℕ) := (i,n+1)
  let z (i : I) := (i,0)
  have hr := rowArray_regular hk
  have hpr := rowArray_progressive hk hp
  have hi (x : I × ℕ) : #I < rowArray k x := by
    rcases x with ⟨i,_|n⟩
    · exact (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp i).trans (lt_finStep_succ _ n)
  have he := h.eventually hk hp hB hu hc ht
  have hmem : U.Eventually fun i => z i ∈ B τ :=
    (hu.small_or_compl_small _).resolve_left (ultra_generator
      (a := rowArray k ∘ z) (fun i => hr (z i)) (fun i => hi _)
      ((hB.generates _).comap z hr fun i => hi _) hu ht)
  obtain ⟨T,hT,hlarge,hkT,hmin⟩ := least_infinite_support
    (fun i => hr (z i)) hu (U.eventually_and hc hz) ht hn
  let J (i) := {n ∈ H i | p i n ∈ F n ∧ z i ∈ B τ ∧
    r i n ∈ B (rowArray k (z i)) ∧ packetCoord p i n ∈ B τ ∧
    r i n ∈ B (rowArray k (packetCoord p i n))}
  have ha : U.Eventually fun i => IsCofinal {n ∈ J i | r i n ∈ B τ} := by
    apply U.eventually_mono (U.eventually_and hh (U.eventually_and hmem he))
    rintro i ⟨hi,hi',m,hm⟩ t
    obtain ⟨l,hl⟩ := omegaStep_tail (hk i) hr hpr (hw i) (r := r i)
      (fun _ => rfl) (hB.generates _)
    obtain ⟨n,hn,htm⟩ := hi (max t (max m l))
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp htm
    obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
    obtain ⟨h₅,h₆,h₇⟩ := hm n h₃
    exact ⟨n,⟨⟨hn,h₅,hi',hl _ h₄,h₆,h₇⟩,hB.transitive _ _ h₆ h₇⟩,h₁⟩
  have hl (ν) (hv : ν < τ) : U.Eventually fun i =>
      ∃ m : ℕ, ∀ n ≥ m, n ∈ J i → r i n ∉ B ν := by
    apply U.eventually_mono (rowTail_avoids (r := r) hk hp hw hB hu ht
      (U.eventually_of_forall (fun i => ⟨0,fun n _ =>
        (hB.generates _).fiber hr hpr rfl⟩)) hv)
    rintro i ⟨m,hm⟩
    exact ⟨m,fun n hn _ => hm n hn⟩
  obtain ⟨g,S,hS,hg,ho⟩ := single_graph_limit hr hpr hB hkT
    (fun x => (mk_set_le _).trans_lt (hi x)) hlarge hmin ha hl
  let x (i) := r i (g i)
  let y (i) := packetCoord p i (g i)
  obtain ⟨W,hW,hs,hw'⟩ := (onSupport_image_local x hr S
    (fun i _ => (mk_set_le S).trans_lt (hi _))).mp ho
  have hws := (hW.small_or_compl_small _).resolve_left hs
  refine ⟨g,W,W.eventually_mono hws (hS.trans hT),hW,
    W.eventually_mono hws (fun i h' => ⟨(hg i h').1.1,(hg i h').1.2.1⟩),?_,hw',?_⟩
  · exact hB.tcf_sandwich (x := x) (y := z) hr hi hW hw'
      (W.eventually_mono hws fun i h' => ⟨(hg i h').1.2.2.2.1,(hg i h').1.2.2.1⟩)
  exact hB.tcf_sandwich (x := x) (y := y) hr hi hW hw'
    (W.eventually_mono hws fun i h' => (hg i h').1.2.2.2.2.symm)

end InfinitaryCombinatorics.PCF
