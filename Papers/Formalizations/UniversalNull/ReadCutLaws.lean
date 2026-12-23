import Formalizations.UniversalNull.ReadProbability

/-! Transfer of the cut axioms and the disjoint-sum equations.
The extra rational and clopen variables are eliminated using the
uniqueness of addition and binary union. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

variable {B : Type u} [CompleteBooleanAlgebra B]

theorem unit_cut_read (t : Name B) (W : Window) :
    OnStone (fun U => UnitCut_d U.model (U.proj (rationalName B))
      (U.proj (ltName B)) (U.proj (ratName B 0)) (U.proj (ratName B 1))
      (U.proj t) (U.proj (windowName B W)))
      (fun w => ClosedUnitCut ((readCuts t).profile w W)) := by
  unfold UnitCut_d ClosedUnitCut
  refine OnStone.conj ?_ (OnStone.conj ?_ ?_)
  · read_rat q
    exact (cut_entry t W q).imp (OnStone.const fun U => by rw [U.lt_iff,not_lt])
  · read_rat q
    exact (OnStone.const fun U => by rw [U.lt_iff,not_lt]).imp (cut_entry t W q)
  read_rat q
  apply (cut_entry t W q).iff
  read_rat r
  exact (OnStone.const fun U => U.lt_iff q r).imp (cut_entry t W r)

def cutSumAt (P : LawCuts) (W V T : Window) :=
  ∀ q r : ℚ, (P W q → P V r → P T (q+r)) ∧ (¬ P W q → ¬ P V r → ¬ P T (q+r))

theorem sum_at_read (t : Name B) (W V T : Window) :
    OnStone (fun U => SumAt_d U.model (U.proj (rationalName B)) (U.proj (sumName B))
      (U.proj t) (U.proj (windowName B W)) (U.proj (windowName B V))
      (U.proj (windowName B T)))
      (fun w => cutSumAt ((readCuts t).profile w) W V T) := by
  unfold SumAt_d cutSumAt
  read_rat q
  read_rat r
  let F (w : Point B) (s : ℚ) := q + r = s →
    let p := (readCuts t).profile w
    (p W q → p V r → p T s) ∧ (¬ p W q → ¬ p V r → ¬ p T s)
  apply OnStone.congr (F := fun w => ∀ s, F w s) (p := fun _ => Iff.rfl)
  · unfold F
    read_rat s
    have a := cut_entry t W q
    have b := cut_entry t V r
    have c := cut_entry t T s
    exact (OnStone.const fun U => U.sum_iff q r s).imp
      ((a.imp (b.imp c)).conj (a.neg.imp (b.neg.imp c.neg)))
  intro w
  exact ⟨fun h => h _ rfl,fun h s e => e ▸ h⟩

def cutSums (P : LawCuts) :=
  ∀ W V : Window, Disjoint (W : Set Bits) V → cutSumAt P W V (W ⊔ V)

set_option maxHeartbeats 1000000 in
theorem sums_read (t : Name B) :
    OnStone (fun U => Sums_d U.model (U.proj (clopenName B))
      (U.proj (rationalName B)) (U.proj (sumName B)) (U.proj t))
      (fun w => cutSums ((readCuts t).profile w)) := by
  unfold Sums_d cutSums
  unfold ApartCell_d JoinCell_d SumAt_d
  read_window W
  read_window V
  let F (w : Point B) := ∀ T : Window, Disjoint (W : Set Bits) V → W ⊔ V = T →
    cutSumAt ((readCuts t).profile w) W V T
  apply OnStone.congr (F := F) (p := fun _ => Iff.rfl)
  · unfold F
    read_window T
    exact (OnStone.const fun U => U.apart_iff W V).imp
      ((OnStone.const fun U => U.join_iff W V T).imp (sum_at_read t W V T))
  intro w
  exact ⟨fun h d => h _ d rfl,fun h _ d e => e ▸ h d⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
