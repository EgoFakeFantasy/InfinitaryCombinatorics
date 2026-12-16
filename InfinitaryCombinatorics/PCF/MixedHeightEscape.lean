import InfinitaryCombinatorics.PCF.MixedHeightTruth

/-!
# A reading above the first limit exists exactly for unbounded hit exponents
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

theorem topHeight.escape_iff (hm : ℵ₀ ≤ μ) (T : Set (ULift.{u} ℕ)) :
    (∃ τ, omegaStep μ < τ ∧ OnSupport (topHeight μ) T τ) ↔
      ∀ n : ℕ, ∃ r ∈ T, n ≤ r.down := by
  constructor
  · rintro ⟨τ,hτ,hr⟩ n
    rcases topHeight.classify hm hr with ⟨r,_,he⟩ | ⟨_,_,hw⟩
    · exact (hτ.not_ge (he.symm.trans_le (finStep_lt_omegaStep μ (r.down+1)).le)).elim
    obtain ⟨_,U,hU,_,he,hh,_⟩ := hw
    by_contra hn
    apply hU.not_eventually_of_forall_not _
      (U.eventually_and he (hh _ (finStep_lt_omegaStep μ n)))
    intro r h
    have hl : r.down < n := lt_of_not_ge (fun h' => hn ⟨r,h.1,h'⟩)
    exact h.2.not_ge ((finStep_strictMono μ).monotone hl)
  intro hh
  have hr (r : ULift.{u} ℕ) : (topHeight μ r).IsRegular :=
    finStep_regular hm _
  have hs (ξ) (hξ : ξ < omegaStep μ) :
      ∃ r ∈ T, ξ < topHeight μ r ∧ topHeight μ r < omegaStep μ := by
    obtain ⟨n,hn⟩ := below_omegaStep hξ
    obtain ⟨r,ht,hr⟩ := hh n
    exact ⟨r,ht,hn.trans_le ((finStep_strictMono μ).monotone
      (Nat.succ_le_succ hr)),finStep_lt_omegaStep _ _⟩
  obtain ⟨τ,hτ,_,ht⟩ := cofinal_support_pp (omegaStep_singular hm) hr hs
  exact ⟨τ,Order.succ_le_iff.mp hτ,ht⟩

end InfinitaryCombinatorics.PCF
