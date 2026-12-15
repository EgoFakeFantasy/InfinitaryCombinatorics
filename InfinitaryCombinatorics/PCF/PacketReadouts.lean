import InfinitaryCombinatorics.PCF.GraphReadout
import InfinitaryCombinatorics.PCF.SinglePacketGraph
import InfinitaryCombinatorics.PCF.CoupledPacketCut
import InfinitaryCombinatorics.PCF.StrictHeightRefinement

/-!
# Real joint laws for the finite-row obstruction in Sh:805, 2.7

The source, packet and original terminal labels are retained in
addition to all the prescribed readouts. A readout may be the terminal
coordinate of the *replacement* site, an unshifted fixed row, or
any other map of the pair. Its label need not be the bad label.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I J : Type u} {k : I → Cardinal.{u}} {B : Cardinal.{u} → Set (I × ℕ)}
  {p : I → ℕ → I} {F : ℕ → Set I} {T : Set I} {R : Set (I × ℕ)}
  {U : Ideal I} {D : Ideal ℕ} {W : Ideal (I × ℕ)} {χ τ : Cardinal.{u}}
  {Z : J → Set (I × ℕ)} {P : (I → ℕ) → Prop}

/-- The same new site ultrafilter reads both the bad triple and
a prescribed family of observables with their original values. -/
structure PacketReadouts (k : I → Cardinal.{u}) (F : ℕ → Set I) (p : I → ℕ → I)
    (τ : Cardinal.{u}) (W : Ideal (I × ℕ)) (d : J → I × ℕ → I × ℕ)
    (Z : J → Set (I × ℕ)) (V : Ideal I) (g : I → ℕ) : Prop where
  packet : SinglePacketGraph k F p V (fun _ => univ) τ g
  keep : ∀ j, V.Eventually fun i => (i,g i) ∈ Z j
  readout : ∀ j (ν : Cardinal.{u}),
    HasTrueCofinality (frame (rowArray k ∘ d j) W) (length ν) ↔
      HasTrueCofinality (frame (fun i => rowArray k (d j (i,g i))) V) (length ν)

theorem CoupledPacket.readouts_of_refinement (h : CoupledPacket k F p U D χ τ W)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) (hB : JechSystem (rowArray k) B)
    (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hT : ℵ₀ ≤ #T) (he : U.Eventually T) (hm : ∀ S : Set I, U.Eventually S → #T ≤ #S)
    (hR : W.Eventually R) (hj : #J ≤ #T) (hz : ∀ j, W.Eventually (Z j))
    (d : J → I × ℕ → I × ℕ)
    (hf : ∀ (X : Type u) [Nonempty X] (Q : X → Set I) (w : X → I → ℕ),
      #X ≤ #T → (∀ x, #T ≤ #(Q x)) → (∀ x, ∀ i ∈ Q x, (i,w x i) ∈ R) →
      ∃ g, P g ∧ ∀ x, #T ≤ #{i ∈ Q x | g i = w x i}) :
    ∃ (g : I → ℕ) (V : Ideal I), P g ∧ PacketReadouts k F p τ W d Z V g ∧
      V.Eventually (fun i => i ∈ T ∧ (i,g i) ∈ R) ∧
      ∀ S : Set I, V.Eventually S → #T ≤ #S := by
  classical
  let L := Option (Option (Option J))
  let r : L → I × ℕ → I × ℕ
    | none => fun z => (z.1,0)
    | some none => fun z => (z.1,z.2+1)
    | some (some none) => fun z => packetCoord p z.1 z.2
    | some (some (some j)) => d j
  let A : L → Set (I × ℕ)
    | some (some (some j)) => Z j
    | _ => univ
  have ha : ∀ j, W.Eventually (A j)
    | none | some none | some (some none) => W.eventually_of_forall (fun _ => trivial)
    | some (some (some j)) => hz j
  have hlo {X : Type u} (hx : #X ≤ #T) : #(Option X) ≤ #T :=
    mk_option.trans_le ((add_le_add hx le_rfl).trans_eq (add_one_eq hT))
  have hl : #L ≤ #T := hlo (hlo (hlo hj))
  have he' : W.Eventually fun z => z.1 ∈ T := by
    rw [← h.left] at he
    exact he
  have hm' : ∀ S : Set I, (W.pushforward Prod.fst).Eventually S → #T ≤ #S :=
    h.left.symm ▸ hm
  have hr := rowArray_regular hk
  have hi (z : I × ℕ) : #I < rowArray k z := by
    rcases z with ⟨i,_|n⟩
    · exact (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp i).trans (lt_finStep_succ _ n)
  let M := {z : I × ℕ | z.1 ∈ T ∧ z ∈ R ∧ p z.1 z.2 ∈ F z.2}
  have hM : W.Eventually M := W.eventually_and he' (W.eventually_and hR h.entry)
  obtain ⟨g,V,hg,hv,hs,hmv,hz',hc⟩ :=
    graph_readouts (P := P) hr (rowArray_progressive hk hp) hB hT hi h.ultra he' hm'
      hM hl ha r (fun X _ Q w hx hq hr' =>
        hf X Q w hx hq (fun x i h' => (hr' x i h').2.1))
  have h₀ : HasTrueCofinality (frame (rowArray k ∘ r none) W) (length τ) := by
    let z (i : I) : I × ℕ := (i,0)
    have hc₀ : HasTrueCofinality (frame (rowArray k ∘ z) U) (length τ) := ht
    have hsrc := (readout_tcf_iff z hr hi hu τ).mpr hc₀
    rw [← h.left] at hsrc
    exact (readout_tcf_iff (r none) hr (rowArray_progressive hk hp) h.ultra τ).mp hsrc
  exact ⟨g,V,hg,⟨⟨hv,V.eventually_mono hs (fun _ h' => ⟨trivial,h'.2.2⟩),
    (hc none τ).mp h₀,(hc (some none) τ).mp h.source,
    (hc (some (some none)) τ).mp h.target⟩,fun j => hz' (some (some (some j))),
    fun j => hc (some (some (some j)))⟩,
    V.eventually_mono hs (fun _ h' => ⟨h'.1,h'.2.1⟩),hmv⟩

/-- No countability or regularity hypothesis on the support. -/
theorem CoupledPacket.readouts (h : CoupledPacket k F p U D χ τ W)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) (hB : JechSystem (rowArray k) B)
    (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hT : ℵ₀ ≤ #T) (he : U.Eventually T) (hm : ∀ S : Set I, U.Eventually S → #T ≤ #S)
    (hR : W.Eventually R) (hj : #J ≤ #T) (hz : ∀ j, W.Eventually (Z j))
    (d : J → I × ℕ → I × ℕ) :
    ∃ (g : I → ℕ) (V : Ideal I), PacketReadouts k F p τ W d Z V g ∧
      V.Eventually (fun i => i ∈ T ∧ (i,g i) ∈ R) ∧
      ∀ S : Set I, V.Eventually S → #T ≤ #S := by
  obtain ⟨g,V,_,h'⟩ := h.readouts_of_refinement (P := fun _ => True)
    hk hp hB hu ht hT he hm hR hj hz d (by
      intro X inst Q w hx hQ _
      obtain ⟨g,hg⟩ := full_graph_refinement hT hx Q hQ w
      exact ⟨g,trivial,hg⟩)
  exact ⟨g,V,h'⟩

/-- At countable support interpolate strictly in *any* prescribed
injective ranking of the chosen support. -/
theorem CoupledPacket.strict_readouts (h : CoupledPacket k F p U D χ τ W)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) (hB : JechSystem (rowArray k) B)
    (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hT : #T = ℵ₀) (he : U.Eventually T) (hm : ∀ S : Set I, U.Eventually S → #T ≤ #S)
    (hR : W.Eventually R) (hj : #J ≤ #T) (hz : ∀ j, W.Eventually (Z j))
    (d : J → I × ℕ → I × ℕ) (r : I → ℕ) (hr : InjOn r T) :
    ∃ (g : ℕ → ℕ) (V : Ideal I), StrictMono g ∧ PacketReadouts k F p τ W d Z V (g ∘ r) ∧
      V.Eventually (fun i => i ∈ T ∧ (i,g (r i)) ∈ R) ∧
      ∀ S : Set I, V.Eventually S → #T ≤ #S := by
  have hu' : ∀ _ : ℕ, IsCofinal (univ : Set ℕ) := fun _ n => ⟨n,trivial,le_rfl⟩
  obtain ⟨b,hb⟩ := strict_height_refinement r _ hu'
  let M := {z : I × ℕ | z.1 ∈ T ∧ z ∈ R ∧ b (r z.1) < z.2}
  have hM : W.Eventually M := W.eventually_and (show W.Eventually fun z => z.1 ∈ T by
    rw [← h.left] at he; exact he) (W.eventually_and hR (h.above (b ∘ r)))
  let P := {w : I → ℕ | ∃ g : ℕ → ℕ, StrictMono g ∧ w = g ∘ r}
  obtain ⟨w,V,⟨g,hg,rfl⟩,hv,hs,hv'⟩ := h.readouts_of_refinement (P := P)
    hk hp hB hu ht hT.ge he hm hM hj hz d (by
      intro X inst Q w hx hQ ha
      obtain ⟨g,hg,_,hmatch⟩ := hb X Q w (hx.trans_eq hT) (fun x => hT.ge.trans (hQ x))
        (fun x => hr.mono (fun i hi => (ha x i hi).1))
        (fun x i hi => ⟨trivial,(ha x i hi).2.2.le⟩)
      exact ⟨g ∘ r,⟨g,hg,rfl⟩,fun x => hT.le.trans (hmatch x)⟩)
  exact ⟨g,V,hg,hv,V.eventually_mono hs fun _ h' => ⟨h'.1,h'.2.2.1⟩,hv'⟩

end InfinitaryCombinatorics.PCF
