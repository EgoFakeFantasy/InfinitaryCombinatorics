import InfinitaryCombinatorics.Principles.Stationary
import InfinitaryCombinatorics.Principles.ClubGuessing
import InfinitaryCombinatorics.PCF.RowCut
import Formalizations.UniversalNull.FreshTagRoom

/-! A regular index order wide enough to make the initial pieces
of a support constant. The last clause gives simultaneous closure
under one arbitrarily chosen bound function. -/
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

structure WideOrder (Ω : Type u) [LinearOrder Ω] (κ : Cardinal.{u}) : Prop where
  big : 𝔠 ≤ κ
  power : κ ^ 𝔠 ≤ κ
  bound : ∀ x : Ω, #(Iic x) ≤ κ
  gap : κ < Order.cof Ω
  stationary : Stationary {x : Ω | 𝔠 < Order.cof (Iio x)}
  close : ∀ f : Ω → Ω, ∃ C, IsClub C ∧ ∀ x ∈ C, ∀ y < x, f y < x

variable {κ : Cardinal.{u}} (c : WideOrder Ω κ)

include c in
theorem WideOrder.large : 𝔠 < Order.cof Ω := c.big.trans_lt c.gap

include c in
theorem WideOrder.uncountable : Order.cof Ω ≠ ℵ₀ :=
  (aleph0_lt_continuum.trans c.large).ne'

include c in
theorem WideOrder.press (S : Ω → Set Ω) (size : ∀ x, #(S x) ≤ 𝔠) :
    ∃ γ : Ω, Stationary {β : Ω | γ < β ∧ ∀ t ∈ S β, t < β → t ≤ γ} := by
  classical
  let A : Set Ω := {x : Ω | 𝔠 < Order.cof (Iio x)}
  have b (x : Ω) (h : x ∈ A) : ∃ γ < x, ∀ t ∈ S x, t < x → t ≤ γ := by
    let w := {t : Iio x | t.val ∈ S x}
    have n : #w ≤ 𝔠 := (mk_le_of_injective
      (f := fun i : w => (⟨i.val.val,i.property⟩ : S x))
      (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun t : S x => t.val) e)))).trans (size x)
    obtain ⟨γ,d⟩ := bound_small (Ω := Iio x) h n
    exact ⟨γ.val,γ.property,fun t m l => (d ⟨t,l⟩ m).le⟩
  let f (x) := if h : x ∈ A then (b x h).choose else x
  have d (x) (h : x ∈ A) : f x < x ∧ ∀ t ∈ S x, t < x → t ≤ f x := by
    rw [show f x = (b x h).choose from dif_pos h]
    exact (b x h).choose_spec
  obtain ⟨γ,k⟩ := Stationary.press_down c.uncountable
    (fun x => (c.bound x).trans_lt c.gap) c.stationary (f := f) (fun x h => (d x h).1)
  exact ⟨γ,k.mono fun x h => h.2 ▸ d x h.1⟩

include c in
theorem WideOrder.choose {A : Set Ω} (m : Stationary A) {X : Type u} (n : #X ≤ κ)
    (f : A → X) :
    ∃ x, Stationary {β | ∃ h : β ∈ A, f ⟨β,h⟩ = x} := by
  classical
  obtain ⟨i,k,_⟩ := m _ (PcfProject.isClub_Ici (Classical.arbitrary Ω))
  let g (β : Ω) := if h : β ∈ A then f ⟨β,h⟩ else f ⟨i,k⟩
  obtain ⟨x,t⟩ := Stationary.stationary_fiber c.uncountable m g (n.trans_lt c.gap)
  refine ⟨x,t.mono fun β h => ⟨h.1,?_⟩⟩
  exact (show g β = f ⟨β,h.1⟩ from dif_pos h.1).symm.trans h.2

include c in
theorem WideOrder.limit {A : Set Ω} (m : Stationary A) (bound : Ω → Ω) :
    ∃ δ : Ω, 𝔠 < Order.cof (Iio δ) ∧
      ∀ α < δ, ∃ β ∈ A, α < β ∧ β < δ ∧ bound β < δ := by
  have pick (α : Ω) : ∃ β ∈ A, α < β := by
    obtain ⟨z,h⟩ := exists_gt α
    obtain ⟨β,k,u⟩ := m _ (PcfProject.isClub_Ici z)
    exact ⟨β,k,h.trans_le u⟩
  choose v h u using pick
  obtain ⟨C,t,r⟩ := c.close (fun i => max (v i) (bound (v i)))
  obtain ⟨δ,k,w⟩ := c.stationary C t
  exact ⟨δ,k,fun i l => ⟨v i,h i,u i,(max_lt_iff.mp (r _ w i l)).1,
    (max_lt_iff.mp (r _ w i l)).2⟩⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
