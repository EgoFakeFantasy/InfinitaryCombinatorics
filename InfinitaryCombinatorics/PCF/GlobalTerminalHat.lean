import InfinitaryCombinatorics.PCF.SlotSpectrumTransport

/-!
# A normal upper bound pins the entire remaining trace to the terminal hat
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

theorem AboveGlobalOmega.terminal_hat (p₀ : AboveGlobalOmega k μ E hd hu)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (q : TracePlateau k μ G E d) :
    ((pointNS hd hu).localize E).Eventually fun j => (j,0) ∈ G (Order.succ (omegaStep μ)) := by
  let T := {j : Point δ | (j,0) ∉ G (Order.succ (omegaStep μ)) ∧ j ∈ E}
  by_contra hn
  have hs : PcfProject.Stationary T := by
    intro D hD
    by_contra hd'
    exact hn ⟨D,hD,fun j hj hj' => hd' ⟨j,hj',hj⟩⟩
  obtain ⟨i,hi,_⟩ := hs _ IsClub.univ
  obtain ⟨U,hU,ht,hs',ν,_,hν,he⟩ :=
    NormalHeight.base.block.succ.stationary (k := k) hd hu ((h.large i).trans (h.below i))
      h.singular h.below h.continuous (fun ρ hρ => by
        obtain ⟨t,ht⟩ := hc _ hρ
        exact ⟨t,fun j hj => ht.trans_le (h.strict.monotone hj)⟩)
      (h.reading 0).regular (fun j => (h.large j).trans (base_lt_horizontalRow k 0 j))
      (fun j _ => ⟨base_lt_horizontalRow k 0 j,q.small_entry h hd (j,0),le_rfl⟩) hs
  have hl : ((pointNS hd hu).localize E).Le U := by
    intro A hA
    exact U.subset_small (U.union_small (hs' _ hA) ht) fun j hj => by
      by_cases hx : j ∈ E
      · exact Or.inl ⟨hj,hx⟩
      exact Or.inr (fun ht' => hx ht'.2)
  have eq : ν = Order.succ (omegaStep μ) :=
    le_antisymm hν (Order.succ_le_iff.mpr (p₀ ν ⟨U,hU,hl,he⟩))
  have hp (t : Point δ × ℕ) : δ < rowArray k t :=
    (h.large t.1).trans (base_lt_horizontalRow k t.2 t.1)
  have hg := ((h.system.readout_iff (rowArray_regular h.aleph)
    (fun t => h.pair_small.trans_lt (hp t)) (fun t => (mk_ord_toType δ).trans_lt (hp t))
    hU.1 (fun j => (j,0))).mp he).1
  rw [eq] at hg
  exact hU.1.not_eventually_of_forall_not (fun _ hj => hj.1.1 hj.2)
    (U.eventually_and ht hg)

end InfinitaryCombinatorics.PCF
