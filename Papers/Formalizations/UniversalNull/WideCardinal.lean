import Formalizations.UniversalNull.WideOrder
import Formalizations.UniversalNull.AlgebraColours

/-! The successor of a suitable power set suffices. No cardinal
arithmetic hypothesis is imposed on the ground model. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

variable {Ω : Type u} [LinearOrder Ω]

variable [WellFoundedLT Ω] [Nonempty Ω] [NoMaxOrder Ω]

variable {κ : Cardinal.{u}} (c : WideOrder Ω κ)

theorem wide_successor (big : 𝔠 < κ) (power : κ ^ 𝔠 ≤ κ) :
    WideOrder (PCF.Point (Order.succ κ)) κ := by
  let τ := Order.succ κ
  have n := aleph0_le_continuum.trans big.le
  have r : τ.IsRegular := isRegular_succ n
  have a : Order.cof (PCF.Point τ) = τ := (Ordinal.cof_toType _).trans r.cof_ord
  have b : κ < Order.cof (PCF.Point τ) := a.symm ▸ Order.lt_succ κ
  refine ⟨big.le,power,?_,b,?_,PCF.club_closed_below r
    ((aleph0_le_continuum.trans_lt big).trans (Order.lt_succ κ))⟩
  · intro t
    have q : #(Iic t) < Order.cof (PCF.Point τ) := by
      simpa only [lift_id] using PcfProject.smallInitialSegments_ord_toType_of_isRegular r t
    exact Order.lt_succ_iff.mp (q.trans_eq a)
  have k : Order.succ (𝔠 : Cardinal.{u}) < τ :=
    (Order.succ_le_of_lt big).trans_lt (Order.lt_succ κ)
  refine (cofinalityPoints_stationary (isRegular_succ aleph0_le_continuum) r k).mono ?_
  exact fun x h => (Order.lt_succ _).trans_eq h.2.symm

theorem wide_window (μ : Cardinal.{u}) (g : 𝔠 ≤ μ) :
    WideOrder (PCF.Point (Order.succ (2 ^ μ))) (2 ^ μ) := by
  apply wide_successor (g.trans_lt (cantor μ))
  rw [← power_mul,Cardinal.mul_eq_left (aleph0_le_continuum.trans g) g
    (aleph0_pos.trans_le aleph0_le_continuum).ne']

theorem bounded_prod {κ : Cardinal.{u}} {X Y : Type u}
    (g : 𝔠 ≤ κ) (a : #X ≤ κ) (b : #Y ≤ κ) : #(X × Y) ≤ κ := by
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' a b).trans_eq (Cardinal.mul_eq_self (aleph0_le_continuum.trans g))

theorem bounded_option {κ : Cardinal.{u}} {X : Type u}
    (g : 𝔠 ≤ κ) (a : #X ≤ κ) : #(Option X) ≤ κ := by
  rw [mk_option]
  exact (add_le_add a (one_le_aleph0.trans (aleph0_le_continuum.trans g))).trans_eq
    (Cardinal.add_eq_self (aleph0_le_continuum.trans g))

def SmallParts (X : Type u) := {S : Set X // #S ≤ 𝔠}

theorem parts_size {X : Type u} (g : 𝔠 ≤ κ) (power : κ ^ 𝔠 ≤ κ)
    (a : #X ≤ κ) : #(SmallParts X) ≤ κ := by
  classical
  let val (s : SmallParts X) : Set X := s.val
  let emb (s : SmallParts X) := Ink.make (show #(val s) ≤ 𝔠 from s.property)
  let f (s : SmallParts X) (i : Label.{u}) := if h : ∃ j, emb s j = i then
    some (h.choose.val) else none
  have recover (s : SmallParts X) (x : X) : x ∈ val s ↔ some x ∈ range (f s) := by
    constructor
    · intro h
      let z : val s := ⟨x,h⟩
      refine ⟨emb s z,?_⟩
      have m := mem_range_self (f := emb s) z
      unfold f
      rw [dif_pos (show ∃ j, emb s j = emb s z from m)]
      exact congrArg (fun y : val s => some y.val) ((emb s).injective m.choose_spec)
    rintro ⟨i,e⟩
    unfold f at e
    split at e
    · rename_i h
      exact Option.some.inj e ▸ h.choose.property
    cases e
  have k : Function.Injective f := by
    intro s t e
    apply Subtype.ext
    exact Set.ext fun x => (recover s x).trans ((congrArg Set.range e) ▸ (recover t x).symm)
  apply (mk_le_of_injective k).trans
  rw [mk_arrow,lift_id,lift_id,label_size]
  exact (power_le_power_right (bounded_option g a)).trans power


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
