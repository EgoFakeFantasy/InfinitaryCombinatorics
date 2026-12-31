import Formalizations.UniversalNull.TreeSupport
import Formalizations.UniversalNull.BirthCode

/-! The local compact hit in the actual expanded endpoint. The code P
was chosen at birth. The old condition q and every node of K can use
the entire later endpoint H. -/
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
variable {S : SamplerFrame b a hb ha Y A U}
variable {Y' : Type u} [CompleteBooleanAlgebra Y']
    {A' U' : ∀ F : Type, [PinSet F] → Type u}
    [∀ F [PinSet F], CompleteBooleanAlgebra (A' F)]
    [∀ F [PinSet F], CompleteBooleanAlgebra (U' F)]
    {S' : SamplerFrame b a hb ha Y' A' U'}

variable {H : Type u} [CompleteBooleanAlgebra H]
    (k : FrameArrow S S') (i : Endpoint Y' H)

variable {t : ℕ → U Unit} {P : CantorCode Y}

def Endpoint.fresh (S' : SamplerFrame b a hb ha Y' A' U') :=
  (i.cols S').left (zeroEvent b a H)

def Endpoint.insertReal (t : ℕ → U Unit) : ℕ → i.expanded S' :=
  fun n => i.inserted S' (k.pos Unit (S.pinned Unit (t n)))

theorem Tracks.inTree_eq (h : Tracks S t P) (K : CompactTree H) :
    i.fresh S' ⊓ inTree (pushTree (i.old S') K) (Endpoint.insertReal k i t) =
      (i.cols S').left ((P.up (i.map.comp k.y)).testTree K b a) := by
  let j := (i.cols S').left
  let Q := P.up (i.map.comp k.y)
  have e (n) : i.fresh S' ⊓ Endpoint.insertReal k i t n =
      i.fresh S' ⊓ j (Q.run b a n) := by
    rw [Endpoint.insertReal,Endpoint.fresh,Tracks.insert k i h n,InfHomClass.map_inf]
  rw [inTree_agree e,CantorCode.testTree,InfHomClass.map_inf,inTree_map]
  rfl

theorem Tracks.hit (h : Tracks S t P) (K : CompactTree H) (q : H) (n : q ≠ ⊥)
    (positive : (P.up (i.map.comp k.y)).positive K b q) :
    i.old S' q ⊓ (i.fresh S' ⊓ inTree (pushTree (i.old S') K)
      (Endpoint.insertReal k i t)) ≠ ⊥ := by
  rw [Tracks.inTree_eq k i h]
  change (i.cols S').left (extend (inputs b a Unit) H q) ⊓ _ ≠ ⊥
  rw [← InfHomClass.map_inf,← BotHomClass.map_bot (i.cols S').left,ne_eq,
    (i.cols S').injL.eq_iff]
  exact CantorCode.tree_positive _ _ b a (ha 0) q n positive

theorem Tracks.hit_below (h : Tracks S t P) (K : CompactTree H) (q : H)
    (positive : (P.up (i.map.comp k.y)).positive K b q) {r : H} (n : r ≠ ⊥) (l : r ≤ q) :
    ∃ w : i.expanded S', w ≠ ⊥ ∧ w ≤ i.old S' r ∧ w ≤ i.fresh S' ∧
      w ≤ inTree (pushTree (i.old S') K) (Endpoint.insertReal k i t) := by
  have pos : (P.up (i.map.comp k.y)).positive K b r :=
    Filter.Eventually.mono positive fun _ a b => a ((trace_le _ _).mpr l b)
  exact ⟨_,Tracks.hit k i h K r n pos,inf_le_left,inf_le_of_right_le inf_le_left,
    inf_le_of_right_le inf_le_right⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
