import InfinitaryCombinatorics.PCF.MarginReflection

/-!
# A simultaneous recurrence theorem for true inner readings
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ τ ν : Cardinal.{u}} {i : Point δ} {T : Set (Point δ)}
  {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {A B : Point δ → ℕ → Cardinal.{u}}
  {K : Ideal (Point δ)} {P : ℕ → Point δ → Point δ → Prop}

/-- The input may have arbitrarily many stations. Each selected owner
ladder works uniformly for all rows and all of its tail ultrafilters,
including those chosen only after seeing the entire ladder. -/
theorem MarginInput.recurrent (h : MarginInput T A B x) (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    ∃ D, IsClub D ∧ ∀ i ∈ T ∩ D, ∃ e, ReturnedMargins T B i e := by
  obtain ⟨G,hG⟩ := jech_9_5 (fun z => (h.reg z).1) (h.progressive hu)
  obtain ⟨D,hD,hc⟩ := margin_returns_club hd hu T (marginTest B G)
  exact ⟨D,hD,fun i hi => h.reflect hG hi.1 (hc i hi)⟩

theorem MarginInput.stationary (h : MarginInput T A B x) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (ht : PcfProject.Stationary T) :
    PcfProject.Stationary {i ∈ T | ∃ e, ReturnedMargins T B i e} := by
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨D,hD,hc⟩ := h.recurrent hd hu
  exact PcfProject.stationary_mono (fun i hi => ⟨hi.1,hc i hi⟩)
    (stationary_inter_isClub (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu) ht hD)

end InfinitaryCombinatorics.PCF
