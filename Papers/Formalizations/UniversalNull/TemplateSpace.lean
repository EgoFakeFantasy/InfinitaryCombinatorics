import Formalizations.UniversalNull.SupportRoot
import Formalizations.UniversalNull.DiagramColours
import Formalizations.UniversalNull.SupportLayout

/-! Count the tables in a fixed universe, recording the point, its
countable subfamily and the values of all common tags. A larger
successor cardinal realizes all width requirements simultaneously. -/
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

structure WitnessTable (s : CutLaw) (a b : Layout.{u}) where
  diagram : DiagramTable s (a.active.stack b.active)
  point : ℕ → Label.{u}
  part : Set Label.{u}
  common : Label.{u} → Label.{u}

structure EnoughTables (s : CutLaw) (κ : Cardinal.{u}) : Prop where
  layouts : #Layout.{u} ≤ κ
  encodes : ∀ a b : Layout.{u}, ∃ X : Type u, #X ≤ κ ∧ Nonempty (WitnessTable s a b ↪ X)

abbrev AllTables (s : CutLaw) := Σ a b : Layout.{u}, WitnessTable s a b

def templateBound (s : CutLaw) : Cardinal.{u+1} :=
  max 𝔠 (max #Layout.{u+1} #(AllTables.{u+1} s))

theorem template_big (s : CutLaw) : 𝔠 ≤ templateBound.{u} s := le_max_left _ _

theorem enough_tables (s : CutLaw) : EnoughTables s (2 ^ templateBound.{u} s) := by
  have l := (cantor (templateBound.{u} s)).le
  constructor
  · exact (le_max_of_le_right (le_max_left _ _)).trans l
  intro a b
  let f (t : WitnessTable s a b) : AllTables.{u+1} s := ⟨a,b,t⟩
  have i : Function.Injective f := by
    intro x y e
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2
  exact ⟨_,(le_max_of_le_right (le_max_right _ _)).trans l,⟨⟨f,i⟩⟩⟩

abbrev IndexOrder (s : CutLaw) := PCF.Point (Order.succ (2 ^ templateBound.{u} s))

theorem index_wide (s : CutLaw) : WideOrder (IndexOrder.{u} s) (2 ^ templateBound s) :=
  wide_window _ (template_big s)

instance (s : CutLaw) : Nonempty (IndexOrder.{u} s) :=
  PCF.point_nonempty (isRegular_succ
    (aleph0_le_continuum.trans ((template_big s).trans (cantor _).le)))

instance (s : CutLaw) : NoMaxOrder (IndexOrder.{u} s) :=
  Cardinal.noMaxOrder (aleph0_le_continuum.trans (index_wide s).big |>.trans (Order.lt_succ _).le)

include c in
theorem WideOrder.uniform {A : Set Ω} (m : Stationary A) {a b : Layout.{u}}
    (n : EnoughTables s κ) (f : A → WitnessTable s a b) :
    ∃ x, Stationary {β | ∃ h : β ∈ A, f ⟨β,h⟩ = x} := by
  obtain ⟨X,w,⟨e⟩⟩ := n.encodes a b
  obtain ⟨y,l⟩ := c.choose m w (e ∘ f)
  obtain ⟨β,⟨k,u⟩,_⟩ := l _ (PcfProject.isClub_Ici (Classical.arbitrary Ω))
  refine ⟨f ⟨β,k⟩,l.mono ?_⟩
  rintro α ⟨h,v⟩
  exact ⟨h,e.injective (v.trans u.symm)⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
