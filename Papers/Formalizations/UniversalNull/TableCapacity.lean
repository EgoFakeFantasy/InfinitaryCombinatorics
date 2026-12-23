import Formalizations.UniversalNull.ChargeThresholds
import Formalizations.UniversalNull.WideCardinal

/-! Encoding bounds closed under products and dependent tables. The
indices may live in a higher universe, as for the bundled finite input types. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

open MeasurableSpace Synchronous
universe v
open Birth

class LabelFits (X : Sort u) : Prop where
  pack : Nonempty (X ↪ Label.{0})

class FitsTable (X : Sort u) : Prop where
  pack : Nonempty (X ↪ Set Label.{0})

theorem LabelFits.of_size {X : Type} (d : #X ≤ 𝔠) : LabelFits X :=
  ⟨d.trans_eq label_size.symm⟩

theorem FitsTable.bound {X : Type} (p : FitsTable X) : #X ≤ 2 ^ (𝔠 : Cardinal.{0}) := by
  have k : #X ≤ #(Set Label.{0}) := p.pack
  rwa [mk_set,label_size] at k

instance LabelFits.prop (P : Prop) : LabelFits P :=
  ⟨⟨⟨fun _ => ⟨∅⟩,fun _ _ _ => Subsingleton.elim _ _⟩⟩⟩

instance LabelFits.label : LabelFits Label.{0} := ⟨⟨Function.Embedding.refl _⟩⟩

instance LabelFits.counted (X : Type) [Countable X] : LabelFits X :=
  LabelFits.of_size ((mk_le_aleph0_iff.mpr inferInstance).trans aleph0_le_continuum)

instance LabelFits.pair {X Y : Type} [a : LabelFits X] [b : LabelFits Y] :
    LabelFits (X × Y) :=
  LabelFits.of_size (size_prod ((show #X ≤ #Label.{0} from a.pack).trans_eq label_size)
    ((show #Y ≤ #Label.{0} from b.pack).trans_eq label_size))

instance FitsTable.predicate : FitsTable Prop := by
  refine ⟨⟨⟨fun p => {x | p},fun p q e => propext ?_⟩⟩⟩
  exact Set.ext_iff.mp e (⟨∅⟩ : Label.{0})

instance FitsTable.from_label {X : Type u} [k : LabelFits X] : FitsTable X := by
  obtain ⟨g⟩ := k.pack
  exact ⟨⟨⟨fun x => {g x},fun _ _ e => g.injective (Set.singleton_injective e)⟩⟩⟩

instance FitsTable.pair {X : Type u} {Y : Type v} [a : FitsTable X] [b : FitsTable Y] :
    FitsTable (X × Y) := by
  obtain ⟨g⟩ := a.pack
  obtain ⟨f⟩ := b.pack
  have h : #(Set Label.{0} × Set Label.{0}) ≤ #(Set Label.{0}) := by
    apply bounded_prod _ le_rfl le_rfl
    rw [mk_set,label_size]
    exact (Cardinal.cantor _).le
  obtain ⟨j⟩ := (show Nonempty ((Set Label.{0} × Set Label.{0}) ↪ Set Label.{0}) from h)
  exact ⟨⟨(g.prodMap f).trans j⟩⟩

instance FitsTable.family {I : Sort u} {X : I → Type v}
    [r : LabelFits I] [p : ∀ i, FitsTable (X i)] : FitsTable (∀ i, X i) := by
  obtain ⟨e⟩ := r.pack
  let f (i : I) := Classical.choice (p i).pack
  let g (a : ∀ i, X i) := Function.extend e (fun i => f i (a i)) (fun _ => ∅)
  have inj : Function.Injective g := by
    intro x y h
    funext i
    apply (f i).injective
    have k := congrFun h (e i)
    unfold g at k
    rwa [e.injective.extend_apply,e.injective.extend_apply] at k
  have b : #(Label.{0} → Set Label.{0}) ≤ #(Set Label.{0}) := by
    rw [mk_arrow,lift_id,lift_id,mk_set,label_size,← power_mul,
      Cardinal.mul_eq_self aleph0_le_continuum]
  obtain ⟨d⟩ := (show Nonempty ((Label.{0} → Set Label.{0}) ↪ Set Label.{0}) from b)
  exact ⟨⟨(⟨g,inj⟩ : (∀ i, X i) ↪ _).trans d⟩⟩

instance FitsTable.subsets {X : Type u} [k : LabelFits X] : FitsTable (Set X) := by
  obtain ⟨e⟩ := k.pack
  exact ⟨⟨⟨fun s => e '' s,Set.image_injective.mpr e.injective⟩⟩⟩

theorem FitsTable.inj {X : Type u} {Y : Type v} {f : X → Y} (e : Function.Injective f)
    [k : FitsTable Y] : FitsTable X := by
  obtain ⟨i⟩ := k.pack
  exact ⟨⟨(⟨f,e⟩ : X ↪ Y).trans i⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
