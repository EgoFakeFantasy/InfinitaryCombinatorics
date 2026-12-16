import InfinitaryCombinatorics.PCF.GlobalTerminalHat

/-!
# The terminal is globally exact once finite returns are excluded
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}
  {hd : δ.IsRegular} {hu : ℵ₀ < δ} {u₀ : SlotMenu G μ E a}
  {W : ULift.{u} ℕ → Ideal (CutFiber P)} {J : Ideal (ULift.{u} ℕ)}
  {s : ULift.{u} ℕ}

theorem AboveGlobalOmega.total (p₀ : AboveGlobalOmega k μ E hd hu)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (q : TracePlateau k μ G E d) (hv : V.IsProper) (he : ((pointNS hd hu).localize E).Le V) :
    HasTrueCofinality (frame (horizontalRow k 0) V) (length (Order.succ (omegaStep μ))) := by
  apply (tcf_iff_on_extensions (h.reading 0).regular
    (V.eventually_of_forall (h.reading 0).prog) hv).mpr
  intro U hU hu'
  have hl : ((pointNS hd hu).localize E).Le U := fun _ ha => hu' _ (he _ ha)
  obtain ⟨ν,_,ht⟩ := (h.reading 0).realize hU
  have hq : ν = Order.succ (omegaStep μ) := by
    refine le_antisymm (le_of_not_gt ?_) (Order.succ_le_iff.mpr (p₀ _ ⟨U,hU,hl,ht⟩))
    intro hn
    have hp (t : Point δ × ℕ) : δ < rowArray k t :=
      (h.large t.1).trans (base_lt_horizontalRow k t.2 t.1)
    have ha := ((h.system.readout_iff (rowArray_regular h.aleph)
      (fun t => h.pair_small.trans_lt (hp t)) (fun t => (mk_ord_toType δ).trans_lt (hp t))
      hU.1 (fun j => (j,0))).mp ht).2 _ hn
    have hm : U.Eventually (fun j => (j,0) ∈ G (Order.succ (omegaStep μ))) :=
      hl _ (p₀.terminal_hat h hc q)
    exact hU.1.not_eventually_of_forall_not (fun _ hj => hj.1 hj.2) (U.eventually_and ha hm)
  exact hq ▸ ht

theorem AboveGlobalOmega.ceiling (p₀ : AboveGlobalOmega k μ E hd hu)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (q : TracePlateau k μ G E d) (hv : V.IsProper) (he : ((pointNS hd hu).localize E).Le V)
    (hf : ∀ j, d ≤ f j) (ht : HasTrueCofinality (frame (pairedRow k f) V) (length τ)) :
    τ ≤ Order.succ (omegaStep μ) := by
  refine le_of_not_gt fun hn => ?_
  have hp (t : Point δ × ℕ) : δ < rowArray k t :=
    (h.large t.1).trans (base_lt_horizontalRow k t.2 t.1)
  have ha := ((h.system.readout_iff (rowArray_regular h.aleph)
    (fun t => h.pair_small.trans_lt (hp t)) (fun t => (mk_ord_toType δ).trans_lt (hp t))
    hv (fun j => (j,f j+1))).mp ht).2 _ hn
  have hm : V.Eventually (fun j => (j,0) ∈ G (Order.succ (omegaStep μ))) :=
    he _ (p₀.terminal_hat h hc q)
  have hl : V.Eventually E := he _ ⟨_,IsClub.univ,fun _ _ hh => hh.1 hh.2⟩
  exact hv.not_eventually_of_forall_not
    (fun j hj => hj.1 (h.system.transitive _ _ hj.2.1 (q.tail _ hj.2.2 _ (hf j))))
    (V.eventually_and ha (V.eventually_and hm hl))

end InfinitaryCombinatorics.PCF
