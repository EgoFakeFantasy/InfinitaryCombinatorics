import Formalizations.CHBracket.FamilyTables

/-!
# Exact lifting of a prescribed row of prefixes

Choose the extensions pointwise in the ground forcing. On an
exceptional row with no extension we retain the prefix itself. This
makes equality of restrictions literal at every index while the
order comparison holds on a filter-large set.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]
open Family Plan

variable [M.Prepared] {s t : WithTop M.Later}

theorem padded (p : M.Step s) :
    (fun j => prefixPlan (M.level s j) (M.sample (p.cut ⊤) j)) =ᶠ[M.U]
      M.sample (p.cut ⊤) := by
  have e := M.sample_cut (p.cut ⊤) s
  rw [Family.cut_cut _ le_top,Family.cut_self] at e
  exact e.symm

theorem prefix_extension (l : s ≤ t) (p : M.Step t) (q : M.Step s)
    (h : q ≤ p.cut s) :
    ∀ᶠ j in M.U, ∃ r ≤ M.sample (p.cut ⊤) j,
      prefixPlan (M.level s j) r = M.sample (q.cut ⊤) j := by
  let r := Family.splice h l
  have le : r.cut ⊤ ≤ p.cut ⊤ := Family.cut_mono (Family.splice_le h l) _
  have eq := M.sample_cut (r.cut ⊤) s
  rw [Family.cut_cut _ le_top,show r.cut s = q from Family.cut_splice h l] at eq
  exact ((M.order.mp le).and eq.symm).mono fun _ e => ⟨_,e⟩

variable [M.Levels]

theorem exact_rows (l : s ≤ t) {p : Stage κ → M.Step t} {q : Stage κ → M.Step s}
    (cp : M.Coded p) (cq : M.Coded q) (h : ∀ᶠ i in M.U, q i ≤ (p i).cut s) :
    ∃ z : Stage κ → M.Step t, M.Coded z ∧ (∀ᶠ i in M.U, z i ≤ p i) ∧
      ∀ i, (z i).cut s = q i := by
  obtain ⟨a,ca,ea⟩ := cp
  obtain ⟨b,cb,eb⟩ := cq
  obtain ⟨f,cf,ef⟩ := M.lift_rows (Levels.fill.grid (M.level_good s).secondCol ca cb)
  refine ⟨_,cf.cut t,h.mono fun i hi => ?_,fun i => ?_⟩
  · have sub : f i ≤ (p i).cut ⊤ := by
      apply M.order.mpr
      filter_upwards [ef i,ea i,eb i,M.prefix_extension l _ _ hi] with j e u v hex
      rw [e,← u,← v,fillPrefix,dite_eq_left hex]
      exact hex.choose_spec.1
    have le := Family.cut_mono sub t
    rwa [Family.cut_cut _ le_top,Family.cut_self] at le
  rw [Family.cut_cut _ l]
  apply M.pad_inj
  apply M.sample_inj
  refine (M.sample_cut (f i) s).trans ?_
  filter_upwards [ef i,eb i,M.padded (q i)] with j e w u
  rw [e,← w,fillPrefix]
  split
  · rename_i d
    exact d.choose_spec.2
  exact u

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
