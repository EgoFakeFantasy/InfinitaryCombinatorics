import Formalizations.CHBracket.ProductRange
import Formalizations.CHBracket.TwoCritical

/-!
# The product measure and the two seeds

For an internal relation E, the pair (κ,j(κ)) belongs to the double
image of E exactly when the set of large rows of E is large. The
family of those rows is evaluated in the source by weak amenability.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower.Source
variable (S : Source κ)

def largeRows (E : Z) : Set (Stage κ) := {i | {j | rowOf E i j} ∈ S.d.large}

theorem largeRows_eq {E : Z} (m : E ∈ S.W.U) :
    S.largeRows E = {i | ∀ᶠ j in S.U, rowOf E i j} :=
  Set.ext fun i => (S.d.measure_iff _ (ModelMeasure.section_mem S.k m i)).symm

theorem mark {E : Z} (m : E ∈ S.W.U) : subsetCode (S.largeRows E) ∈ S.W.U := by
  rw [S.largeRows_eq m]
  exact S.d.trace S.k E m

theorem product_large {E : Z} (m : E ∈ S.W.U) :
    S.largeRows E ∈ S.d.large ↔ ∀ᶠ i in S.U, ∀ᶠ j in S.U, rowOf E i j := by
  rw [← S.d.measure_iff _ (S.mark m),S.largeRows_eq m]
  rfl

theorem product_countable {Y : Type} [Countable Y] {P : Y → Stage κ → Stage κ → Prop}
    (h : ∀ y, ∀ᶠ i in S.U, ∀ᶠ j in S.U, P y i j) :
    ∀ᶠ i in S.U, ∀ᶠ j in S.U, ∀ y, P y i j :=
  (S.C.countMeet S.unc h).mono fun _ e => S.C.countMeet S.unc e

theorem product_wf :
    WellFounded (fun a b : S.arrays =>
      ∀ᶠ i in S.U, ∀ᶠ j in S.U, (a.cell i j).val ∈ (b.cell i j).val) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f,h⟩
  obtain ⟨i,u⟩ := (S.product_countable
    (P := fun n i j => ((f (n+1)).cell i j).val ∈ ((f n).cell i j).val) h).exists
  obtain ⟨j,v⟩ := u.exists
  exact (wellFounded_iff_isEmpty_descending_chain.mp ZFSet.mem_wf).elim
    ⟨fun n => ((f n).cell i j).val,v⟩

variable (g : S.Listed)

theorem first_coordinate : S.twice g (S.horizontal S.diag) = K κ := by
  rw [S.on_first,S.diagonal]
  exact S.first_seed g

theorem second_coordinate : S.twice g (S.vertical S.diag) = S.j (K κ) := by
  rw [S.on_second,S.diagonal]
  exact S.sigma_seed g

theorem product_test {n : ℕ} (p : Test n) (a : Fin n → S.arrays) :
    p.eval (S.second g).world (fun t => S.twice g (a t)) ↔
      ∀ᶠ i in S.U, ∀ᶠ j in S.U, p.eval S.W (fun t => ((a t).cell i j).val) := by
  have r : ∀ᶠ i in S.U, ∀ᶠ j in S.U,
      p.eval (S.second g).world (fun t => S.twice g (a t)) ↔
      p.eval S.W (fun t => ((a t).cell i j).val) := by
    refine ((S.second g).test_los p (S.rows ∘ a)).mono fun i hi => ?_
    exact (S.test_los p (fun t => (a t).row i)).mono fun j hj => hi.trans hj
  constructor
  · exact fun h => r.mono (fun _ e => e.mono fun _ d => d.mp h)
  intro h
  obtain ⟨_,u,v⟩ := (r.and h).exists
  obtain ⟨_,p,q⟩ := (u.and v).exists
  exact p.mpr q

theorem product_seed {E : Z} (m : E ∈ S.W.U) :
    (K κ).pair (S.j (K κ)) ∈ (S.kMap g).j (S.j E) ↔ S.largeRows E ∈ S.d.large := by
  have h := S.product_test g (.edge 2 0 1)
    ![S.horizontal S.diag,S.vertical S.diag,S.horizontal (S.const ⟨E,m⟩)]
  change (S.twice g (S.horizontal S.diag)).pair (S.twice g (S.vertical S.diag)) ∈
    S.twice g (S.horizontal (S.const ⟨E,m⟩)) ↔ ∀ᶠ i in S.U, ∀ᶠ j in S.U, rowOf E i j at h
  rw [S.first_coordinate,S.second_coordinate,S.on_first,← S.j_val ⟨E,m⟩] at h
  exact h.trans (S.product_large m).symm

end InternalPower.Source
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
