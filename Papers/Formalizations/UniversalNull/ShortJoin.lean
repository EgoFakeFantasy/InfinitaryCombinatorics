import Formalizations.UniversalNull.CountableSelection
import Formalizations.UniversalNull.CaptureCriterion

/-! An arbitrary join can be reduced locally to a countable subjoin.
Stabilize the supremum of the inner approximations together. There
is no size restriction on the family of summands. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Ω : Type u} [LinearOrder Ω]
variable {p q : Prep s Ω} {v : p.Q} {B : Completion (Joint s Ω)}

theorem Prep.read_join_inside (room : Room Ω) (F : I → Completion (Joint s Ω)) (p : Prep s Ω) :
    ∃ q ≤ p, q.Read (⨆ i, F i) (⨆ i, q.inside (F i)) := by
  let a (r : Prep s Ω) := ⨆ i, r.inside (F i)
  have inc {r t : Prep s Ω} (h : t ≤ r) : (Prep.up h).map (a r) ≤ a t := by
    unfold a
    rw [_root_.map_iSup]
    exact iSup_mono fun i => Prep.inside_mono _ h
  obtain ⟨q,h,d⟩ := Prep.stabilize room a inc p
  refine ⟨q,h,?_⟩
  change q.zone ⊓ (⨆ i, F i) = q.cell (a q)
  refine le_antisymm ?_ (le_inf (q.cell_zone _) ?_)
  · rw [inf_iSup_eq]
    refine iSup_le fun i => ?_
    rw [← disjoint_compl_right_iff,disjoint_iff,inf_assoc]
    by_contra k
    obtain ⟨z,⟨l,_⟩,u⟩ := Joint.shared (x := q.unitJoint) k
    change z.base ≤ q at l
    have m : z.val ≤ z.base.inside (F i) :=
      Prep.le_inside (z.cell_val.le.trans (u.trans inf_le_left))
    have b : z.val ≤ (Prep.up l).map (a q) := by
      rw [d z.base l]
      exact m.trans (le_iSup (fun j => z.base.inside (F j)) i)
    have e := z.cell_val.ge.trans (Prep.cell_le l b)
    exact cone_pos z (bot_unique ((le_inf e (u.trans inf_le_right)).trans inf_compl_eq_bot.le))
  unfold a
  rw [Prep.cell_iSup]
  exact iSup_mono fun i => q.inside_le _

theorem Prep.short_join (room : Room Ω) (F : I → Completion (Joint s Ω)) (p : Prep s Ω) :
    ∃ q ≤ p, ∃ T : Set I, T.Countable ∧
      q.zone ⊓ (⨆ i, F i) ≤ ⨆ i : T, F i.val := by
  obtain ⟨q,h,d⟩ := Prep.read_join_inside room F p
  obtain ⟨T,k,e⟩ := q.good.charged.subjoin fun i => q.inside (F i)
  refine ⟨q,h,T,k,d.le.trans ((q.cell_mono e).trans ?_)⟩
  rw [Prep.cell_iSup]
  exact iSup_mono fun i => q.inside_le _

theorem Prep.select_any (room : Room Ω) {X : I → RealFamily (Completion (Joint s Ω))}
    {a : ℕ → p.Q} (h : p.cell v ≤ (RealFamily.union X).val (p.cell ∘ a)) :
    ∃ q, ∃ l : q ≤ p, ∃ T : Set I, T.Countable ∧
      q.Member (RealFamily.part X T) ((Prep.up l).map v) ((Prep.up l).map ∘ a) := by
  obtain ⟨q,l,T,k,d⟩ := Prep.short_join room (fun i => (X i).val (p.cell ∘ a)) p
  refine ⟨q,l,T,k,Prep.member_of_read (q.read_cell _) (fun n => (p.read_cell (a n)).up l) ?_⟩
  rw [← Prep.cell_step l]
  exact (inf_le_inf_left _ h).trans d

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
