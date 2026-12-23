import Formalizations.UniversalNull.SingleSlotLaw

/-! The two strict quotient names follow from the general identities,
even when the positions are dependent over the ground column. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

open MassOp
variable {b : Measure Bool} [IsProbabilityMeasure b] {a : Measure ℕ} [IsProbabilityMeasure a]
    {hb : ∀ i, 0 < b {i}} {ha : ∀ i, 0 < a {i}}
    {Y : Type u} [CompleteBooleanAlgebra Y]
    {A U : ∀ F : Type, [PinSet F] → Type u}
    [∀ F [PinSet F], CompleteBooleanAlgebra (A F)]
    [∀ F [PinSet F], CompleteBooleanAlgebra (U F)]
variable {S : SamplerFrame b a hb ha Y A U} (D : SamplerData S)

theorem SamplerFrame.row_left (S : SamplerFrame b a hb ha Y A U)
    {F G : Type} [PinSet F] [PinSet G] [PinSet I] [PinSet J]
    (f : F ↪ G) (d : I ↪ J) (v : U F) :
    S.row (f.sumMap d) (S.row (inLeft F I) v) = S.row (inLeft G J) (S.row f v) := by
  rw [← S.row_comp,← S.row_comp]
  have e : (inLeft F I).trans (f.sumMap d) = f.trans (inLeft G J) := by
    apply Function.Embedding.ext; intro x; rfl
  rw [e]

theorem SamplerData.single_forward (C : Table) (i : Fin C.n) (t : U Unit)
    (x : Point (A (Fin C.n))) (hx : x (S.position (onlyAt i) (S.pinned Unit t))) :
    slotName (distribution (law b a) _) (D.forward C).op (cyl (C.c i)) x
      (singleIso b a _ (S.sample Unit t)) = 1 := by
  have eq := D.rho C (onlyAt i) (J := Unit) MeasurableSet.univ (S.row (inLeft Unit Unit) t)
  rw [← S.pick,S.row_left,S.pin,← S.pos_pin,mass_base_full,one_slotLaw] at eq
  have v := congrFun eq x
  rw [bit,indicator_of_mem (show x ∈ traceSet _ from hx)] at v
  exact v

theorem SamplerData.single_reverse (t : U Unit) :
    ∀ᶠ x in residual (Point (Extension (inputs b a Unit) Y)),
      x (S.sample Unit t) → D.reverse.val x (S.pinned Unit t) = 1 := by
  have eq := D.tau (J := Unit) MeasurableSet.univ (S.row (inLeft Unit Unit) t)
  rw [S.pin,← S.pick,split_prefix,mass_base_full,mass_base_full] at eq
  filter_upwards [D.reverse.op.read (S.pinned Unit t)] with x hx h
  rw [← hx]
  exact (congrFun eq x).trans (indicator_of_mem (show x ∈ traceSet _ from h) _)

open Relative
include D in
theorem SamplerData.both :
    ∃ c : Columns (S.pinned Unit) (S.sample Unit),
      (∀ t, c.left (S.pinned Unit t) = c.right (S.sample Unit t)) ∧
      (∃ p, StrictName (project c.left) p) ∧ (∃ q, StrictName (project c.right) q) := by
  let β := S.act Unit
  let δ := S.baseAct.append (tupleMotion b a hb ha Unit)
  let k := fun (C : Table) (i : Fin C.n) => S.position (onlyAt i)
  let l : FixedAction Move (S.pinned Unit) := ⟨β.map,β.one,β.mul,S.pin_fix Unit⟩
  let r : FixedAction Move (S.sample Unit) := ⟨δ.map,δ.one,δ.mul,S.sample_fix Unit⟩
  refine both_directions (S.pinned Unit) (S.sample Unit) (fun C => (D.forward C).op)
    (fun C => (D.forward C).strict) b a hb ha (distribution _ _) (singleIso b a _) k
    (fun C i => ⟨_,(D.posProb (onlyAt i)).property⟩) ?_ D.possible (S.pinned_inj Unit)
    (S.sample_inj Unit) l r D.reverse.strict D.single_reverse D.hit
  exact fun C i t => Eventually.of_forall (D.single_forward C i t)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
