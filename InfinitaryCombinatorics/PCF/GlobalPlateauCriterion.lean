import InfinitaryCombinatorics.PCF.GlobalTraceLaw

/-!
# An exact finite-successor criterion using only cofinally many fixed original rows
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

theorem TerminalPlateau.over_trace (q : TerminalPlateau G μ T r d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hc : ∀ ξ < μ, ∃ j, ξ < k j)
    (n : ℕ) (hn : d ≤ n) :
    HasTrueCofinality (frame (horizontalRow k (n+1)) ((pointNS hd h.uncountable).localize T))
      (length (finStep μ (r+1))) :=
  q.fixed h (global_trace_proper hd h.uncountable q.stationary)
    (h.trace_cofinal hd hc T) ⟨_,IsClub.univ,fun _ _ hh => hh.1 hh.2⟩
    (Or.inr (Nat.lt_succ_of_le hn))

theorem CutRowData.plateau_iff (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ ξ < μ, ∃ j, ξ < k j) (E : Set (Point δ)) (r : ℕ) :
    finStep μ (r+1) ∈ ReadingSet (horizontalRow k 0) ((pointNS hd h.uncountable).localize E) ↔
      ∃ T ⊆ E, PcfProject.Stationary T ∧ ∀ b : ℕ, ∃ n ≥ b,
        HasTrueCofinality (frame (horizontalRow k (n+1))
          ((pointNS hd h.uncountable).localize T)) (length (finStep μ (r+1))) := by
  constructor
  · intro hr
    obtain ⟨T,hT,d,f⟩ := h.plateau hd hc hr
    exact ⟨T,hT,f.stationary,fun b => ⟨max b d, le_max_left _ _,
      f.over_trace h hd hc _ (le_max_right _ _)⟩⟩
  rintro ⟨T,hT,hs,ha⟩
  let J := (pointNS hd h.uncountable).localize T
  have hp := global_trace_proper hd h.uncountable hs
  have ht : HasTrueCofinality (frame (horizontalRow k 0) J) (length (finStep μ (r+1))) := by
    apply h.countable_return hp (h.trace_cofinal hd hc T)
      (global_trace_countable hd h.uncountable T)
    intro b
    obtain ⟨n,hn,h'⟩ := ha b
    exact ⟨fun _ => n,J.eventually_of_forall (fun _ => hn),h'⟩
  obtain ⟨V,hV,he⟩ := exists_ultrafilterDual_ideal_extending J hp
  have hf : ((pointNS hd h.uncountable).localize E).Le J := by
    intro A hA
    exact (pointNS hd h.uncountable).subset_small hA fun _ hj => ⟨hj.1,hT hj.2⟩
  have hw := h.reading 0
  exact ⟨V,hV,Ideal.le_trans hf he,
    (tcf_iff_on_extensions hw.regular (J.eventually_of_forall hw.prog) hp).mp ht V hV he⟩

end InfinitaryCombinatorics.PCF
