import InfinitaryCombinatorics.PCF.SlotExactSpectrum

/-!
# Finite terminal return or exact cofinite escape on an original reservoir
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

/-- This is a necessary alternative at the global top, not a solution of
the below-μ part of Sh:805, Theorem 2.7. The proper-law, same-projection
version on the escaping side is `SlotRealization.simultaneous`. -/
theorem FiniteRowClub.top_return_alternatives (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) :
    ∃ C E G d a, (∀ j ∈ E, Order.cof (Iio j) = ℵ₀) ∧
      CutRowData k μ G C ∧ TracePlateau k μ G E d ∧ d ≤ a ∧
      ClubReservoir E (HighContact k E a) ∧
      ((∃ T ⊆ E, ∃ r b, TerminalPlateau G μ T r b) ∨
        (AboveGlobalOmega k μ E hd hu ∧
          HasTrueCofinality (frame (horizontalRow k 0) ((pointNS hd hu).localize E))
            (length (Order.succ (omegaStep μ))) ∧
          ∃ u₀ : SlotMenu G μ E a, ∃ f m, ∃ W : ULift.{u} ℕ → Ideal (CutFiber (HighContact k E a)),
            SlotRealization u₀ hd hu f m W ∧
            HasTrueCofinality (frame (slotValue u₀) (heightFr univ))
              (length (Order.succ (omegaStep μ))))) := by
  let S := {j : Point δ | Order.cof (Iio j) = ℵ₀}
  have hs : PcfProject.Stationary S := by
    intro D hD
    obtain ⟨t,ht,hl⟩ := club_cof_point isRegular_aleph0 hd hu hD
    exact ⟨t,ht,strictLimitPoints_subset_of_dirSupClosed hD.dirSupClosed hl⟩
  obtain ⟨C,E,G,d,a,hE,h,q,ha,w⟩ := hf.reservoir hm hd hu hk hb hg hc he hw hbad hs
  refine ⟨C,E,G,d,a,fun _ hj => hE hj,h,q,ha,w,?_⟩
  rcases h.top_alternatives hd he E with hl|hl
  · exact Or.inl hl
  obtain ⟨z⟩ := hl.menu h he q.stationary (fun _ hj => hE hj) a
  obtain ⟨f,m,W,hw⟩ := z.realize w hd hu
  exact Or.inr ⟨hl,hl.total h he q (global_trace_proper hd hu q.stationary)
    (fun _ hs => hs),z,f,m,W,hw,hw.cofinite h he w q hl ha
      (heightFr_proper (fun n => ⟨n,mem_univ _,le_rfl⟩)) (fun _ hs => hs)⟩

end InfinitaryCombinatorics.PCF
