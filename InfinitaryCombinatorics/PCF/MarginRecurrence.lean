import InfinitaryCombinatorics.PCF.SplitLowOrShift

/-!
# One club closes under earlier witnesses of every finite prefix of tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ τ ν : Cardinal.{u}} {i : Point δ} {T : Set (Point δ)}
  {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {A B : Point δ → ℕ → Cardinal.{u}}
  {K : Ideal (Point δ)} {P : ℕ → Point δ → Point δ → Prop}

/-- At station i, a source l < i with the first N tests at i
has an intermediate witness j from the original stationary family.
The test at l may depend on j. No stationary intersection is taken. -/
def MarginReturns (T : Set (Point δ)) (P : ℕ → Point δ → Point δ → Prop)
    (i : Point δ) : Prop :=
  ∀ n, ∀ l < i, (∀ m ≤ n, P m i l) →
    ∃ j ∈ T, l < j ∧ j < i ∧ ∀ m ≤ n, P m j l

theorem margin_returns_club (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (T : Set (Point δ)) (P : ℕ → Point δ → Point δ → Prop) :
    ∃ D, IsClub D ∧ ∀ i ∈ T ∩ D, MarginReturns T P i := by
  classical
  let W (n : ℕ) (l j : Point δ) := j ∈ T ∧ l < j ∧ ∀ m ≤ n, P m j l
  have step (n : ℕ) (l : Point δ) : ∃ j, (∃ t, W n l t) → W n l j := by
    by_cases h : ∃ t, W n l t
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨l,fun h' => (h h').elim⟩
  choose w hw using step
  choose D hD hcl using fun n => club_closed_below hd hu (w n)
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  refine ⟨⋂ n, D n,IsClub.iInter (hco.trans_ne hu.ne') hω hD,?_⟩
  intro i hi n l hl hp
  have h := hw n l ⟨i,hi.1,hl,hp⟩
  exact ⟨w n l,h.1,h.2.1,hcl n i (mem_iInter.mp hi.2 n) l hl,h.2.2⟩

end InfinitaryCombinatorics.PCF
