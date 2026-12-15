import InfinitaryCombinatorics.PCF.StrictGraphLimit
import InfinitaryCombinatorics.PCF.SingleGraphClub

/-!
# A strictly increasing single graph on any preassigned site ranking

For a countably supported witness any injection to the natural numbers
can be fixed in advance. This gives strict growth on a ladder in its
original order when the injection is its inverse enumeration. The
admissible height menu is met on every rank, including ranks not used
by the final ultrafilter.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}

theorem FinitePacketMap.strict_graph (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hn : τ ∉ range (fun i => Order.succ (omegaStep (k i))))
    {Z : Set I} (hz : U.Eventually Z) (d : I → ℕ) (hd : Set.InjOn d Z)
    (H : ℕ → Set ℕ) (hh : ∀ n, IsCofinal (H n)) :
    ∃ (g : ℕ → ℕ) (W : Ideal I), StrictMono g ∧ (∀ n, g n ∈ H n) ∧
      W.Eventually (C ∩ Z : Set I) ∧ SinglePacketGraph k F p W (H ∘ d) τ (g ∘ d) := by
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
  let R (i : I) (n : ℕ) : Prop := p i n ∈ F n ∧ z i ∈ B τ ∧
    r i n ∈ B (rowArray k (z i)) ∧ packetCoord p i n ∈ B τ ∧
    r i n ∈ B (rowArray k (packetCoord p i n))
  have ha : U.Eventually fun i => IsCofinal {n ∈ H (d i) | R i n ∧ r i n ∈ B τ} := by
    apply U.eventually_mono (U.eventually_and hmem he)
    rintro i ⟨hi',m,hm⟩ t
    obtain ⟨l,hl⟩ := omegaStep_tail (hk i) hr hpr (hw i) (r := r i)
      (fun _ => rfl) (hB.generates _)
    obtain ⟨n,hn,htm⟩ := hh (d i) (max t (max m l))
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp htm
    obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
    obtain ⟨h₅,h₆,h₇⟩ := hm n h₃
    exact ⟨n,⟨hn,⟨h₅,hi',hl _ h₄,h₆,h₇⟩,hB.transitive _ _ h₆ h₇⟩,h₁⟩
  have hl (ν) (hv : ν < τ) : U.Eventually fun i =>
      ∃ m : ℕ, ∀ n ≥ m, r i n ∉ B ν :=
    rowTail_avoids (r := r) hk hp hw hB hu ht
      (U.eventually_of_forall (fun i => ⟨0,fun n _ =>
        (hB.generates _).fiber hr hpr rfl⟩)) hv
  have ht' : Set.InjOn d T := hd.mono (hT.trans inter_subset_right)
  have htc : T.Countable := MapsTo.countable_of_injOn (f := d)
    (fun _ _ => mem_univ _) ht' (Set.to_countable _)
  obtain ⟨g,S,hg,hmenu,hS,hpS,ho⟩ := strict_graph_limit (R := R) (r := r) hr hpr hB
    (le_antisymm (le_aleph0_iff_set_countable.mpr htc) hkT)
    (fun x => (mk_set_le _).trans_lt (hi x)) hlarge hmin ht' hh ha hl
  let x (i) := r i (g (d i))
  let y (i) := packetCoord p i (g (d i))
  obtain ⟨W,hW,hs,hw'⟩ := (onSupport_image_local x hr S
    (fun i _ => (mk_set_le S).trans_lt (hi _))).mp ho
  have hws := (hW.small_or_compl_small _).resolve_left hs
  refine ⟨g,W,hg,hmenu,W.eventually_mono hws (hS.trans hT),hW,
    W.eventually_mono hws (fun i h' => ⟨hmenu (d i),(hpS i h').1⟩),?_,hw',?_⟩
  · exact hB.tcf_sandwich (x := x) (y := z) hr hi hW hw'
      (W.eventually_mono hws fun i h' => ⟨(hpS i h').2.2.1,(hpS i h').2.1⟩)
  exact hB.tcf_sandwich (x := x) (y := y) hr hi hW hw'
    (W.eventually_mono hws fun i h' => (hpS i h').2.2.2.symm)

end InfinitaryCombinatorics.PCF
