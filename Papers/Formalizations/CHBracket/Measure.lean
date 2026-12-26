import Formalizations.CHBracket.Cube
import Mathlib.Order.Filter.FilterProduct
import InfinitaryCombinatorics.PCF.HistoryBound

/-!
# Measurability in the ambient universe

The only measure hypothesis is a nonprincipal κ-complete
ultrafilter on the initial ordinal of an uncountable κ. We derive
regularity and the strong limit property. Normality is unnecessary
when one takes the first nonconstant ordinal in the ultrapower.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

abbrev Stage (κ : Cardinal.{0}) := κ.ord.ToType

structure MeasureAt (κ : Cardinal.{0}) where
  unc : ℵ₀ < κ
  ultra : Ultrafilter (Stage κ)
  free : ∀ i : Stage κ, ∀ᶠ j in (ultra : Filter (Stage κ)), j ≠ i
  meet : ∀ {Y : Type}, #Y < κ → ∀ {P : Y → Stage κ → Prop},
    (∀ y, ∀ᶠ i in (ultra : Filter (Stage κ)), P y i) →
    ∀ᶠ i in (ultra : Filter (Stage κ)), ∀ y, P y i

def IsMeasurable (κ : Cardinal.{0}) : Prop := Nonempty (MeasureAt κ)

namespace MeasureAt

variable {κ : Cardinal.{0}} (M : MeasureAt κ) {Y : Type}

abbrev U := (M.ultra : Filter (Stage κ))

theorem all_countable [Countable Y] {P : Y → Stage κ → Prop}
    (h : ∀ y, ∀ᶠ i in M.U, P y i) : ∀ᶠ i in M.U, ∀ y, P y i :=
  M.meet (mk_le_aleph0.trans_lt M.unc) h

theorem dichotomy (P : Stage κ → Prop) :
    (∀ᶠ i in M.U, P i) ∨ ∀ᶠ i in M.U, ¬ P i := M.ultra.em _

theorem one {P : Y → Stage κ → Prop} (small : #Y < κ)
    (h : ∀ᶠ i in M.U, ∃ y, P y i) : ∃ y, ∀ᶠ i in M.U, P y i := by
  by_contra! bad
  have miss := M.meet small (P := fun y i => ¬ P y i)
    bad
  obtain ⟨_,⟨y,hy⟩,hn⟩ := (h.and miss).exists
  exact hn y hy

theorem constant (small : #Y < κ) (f : Stage κ → Y) :
    ∃ y, ∀ᶠ i in M.U, f i = y :=
  M.one (P := fun y i => f i = y) small (Eventually.of_forall fun _ => ⟨_,rfl⟩)

theorem initial (i : Stage κ) : #(Iio i) < κ := Cardinal.lt_ord.mp (Ordinal.typein_lt_self i)

theorem high (i : Stage κ) : ∀ᶠ j in M.U, i < j := by
  have h := M.meet (initial i) (P := fun a j => j ≠ a.val) (fun a => M.free a.val)
  exact (h.and (M.free i)).mono fun j u =>
    lt_of_le_of_ne (le_of_not_gt fun l => u.1 ⟨j,l⟩ rfl) (Ne.symm u.2)

include M

theorem regular : κ.IsRegular := by
  refine ⟨M.unc.le,le_of_not_gt fun lt => ?_⟩
  obtain ⟨s,co,size⟩ := Order.exists_cof_eq (Stage κ)
  have size : #s = κ.ord.cof := size.trans (Ordinal.cof_toType _)
  obtain ⟨i,h⟩ := (M.meet (size.trans_lt lt) (P := fun a i => a.val < i)
    (fun a => M.high a.val)).exists
  obtain ⟨j,hj,le⟩ := co i
  exact (h ⟨j,hj⟩).not_ge le

theorem limit : κ.IsStrongLimit := by
  refine ⟨(aleph0_pos.trans M.unc).ne',fun {c} hc => lt_of_not_ge fun le => ?_⟩
  have emb : #(Stage κ) ≤ #(Set (Stage c)) := by
    simp only [Stage,mk_set,mk_ord_toType]
    exact le
  obtain ⟨f⟩ := emb
  let S : Set (Stage c) := {a | ∀ᶠ i in M.U, a ∈ f i}
  have e (a : Stage c) : ∀ᶠ i in M.U, a ∈ f i ↔ a ∈ S := by
    rcases M.dichotomy (fun i => a ∈ f i) with p|p
    · exact p.mono fun _ h => iff_of_true h p
    have no : a ∉ S := fun h => by
      obtain ⟨_,hp,hn⟩ := ((show ∀ᶠ i in M.U, a ∈ f i from h).and p).exists
      exact hn hp
    exact p.mono fun _ h => iff_of_false h no
  have many := M.meet ((mk_ord_toType c).trans_lt hc) e
  obtain ⟨i,hi⟩ := many.exists
  obtain ⟨j,hj,ne⟩ := (many.and (M.free i)).exists
  exact ne (f.injective ((Set.ext hj).trans (Set.ext hi).symm))

theorem inaccessible : κ.IsInaccessible :=
  isInaccessible_def.mpr ⟨M.unc,M.regular,M.limit⟩

theorem continuum_small : (𝔠 : Cardinal.{0}) < κ :=
  two_power_aleph0.symm.trans_lt (M.limit.isStrongPrelimit M.unc)

theorem large : ℵ₁ < κ := aleph_one_le_continuum.trans_lt M.continuum_small

theorem power_small {X Y : Type} (x : #X < κ) (y : #Y < κ) : #(X → Y) < κ := by
  simpa only [mk_arrow,lift_id] using PCF.power_lt_limit M.limit y x

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
