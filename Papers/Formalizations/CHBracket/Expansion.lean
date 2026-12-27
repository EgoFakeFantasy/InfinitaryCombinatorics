import Formalizations.CHBracket.SkolemClosure

/-!
# A step of the joint construction

Source sets are made transitive, equipped with well-orderings, and
closed under short sequences. Every target representative gives a trace
on the critical ordinal, whether or not the representative is constant.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal Filter
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
namespace Reflection
variable {κ : Cardinal.{0}} {m : MeasureAt κ} {n : ℕ}

abbrev topNode (l : ℵ₀ ≤ κ) : Node κ := ⟨K κ,light_k l⟩
abbrev ordNode (l : ℵ₀ ≤ κ) (i : Stage κ) : Node κ := ⟨idx i,(light_k l).down (entry i)⟩

def orderType (x : Node κ) : Ordinal.{0} := x.val.card.ord

def enumerate (x : Node κ) : ↥(orderType x).toZFSet ≃ ↥x.val := by
  apply Classical.choice
  apply Cardinal.eq.mp
  rw [ZFSet.cardinalMk_coe_sort,ZFSet.cardinalMk_coe_sort,Ordinal.card_toZFSet,orderType,card_ord]

variable (m : MeasureAt κ)

def lengthNode (x : Node κ) : Node κ :=
  ⟨(orderType x).toZFSet,light_ord m.unc.le (by rw [orderType,card_ord]; exact x.property.card)⟩

def tableNode (x : Node κ) : Node κ :=
  ⟨ZFSet.range (fun i => ZFSet.pair i.val (enumerate x i).val),
   light_range m.unc.le (lengthNode m x).property.size (fun i =>
     ((lengthNode m x).property.down i.property).pair m.unc.le
       (x.property.down (enumerate x i).property))⟩

def sequenceNode (i : Stage κ) (f : Iio i → Node κ) : Node κ :=
  ⟨seq i (fun a => (f a).val),
   light_sequence m.unc.le (MeasureAt.initial i).le (fun a =>
     (ordNode m.unc.le a.val).property.pair m.unc.le (f a).property)⟩

def shadow (f : Stream κ) : Node κ :=
  ⟨ZFSet.sep (fun z => ∀ᶠ i in m.U, z ∈ (f i).val) (K κ),
    (light_k m.unc.le).sub m.unc.le (fun _ e => (ZFSet.mem_sep.mp e).1)⟩

theorem shadow_spec (f : Stream κ) (z : Z) :
    z ∈ (shadow m f).val ↔ z ∈ K κ ∧ ∀ᶠ i in m.U, z ∈ (f i).val :=
  ZFSet.mem_sep (x := K κ) (y := z) (p := fun z => ∀ᶠ i in m.U, z ∈ (f i).val)

def grow (p : Pool κ) : Set (Node κ) :=
  (⋃ x : p.1, Set.range (node x.val)) ∪
  Set.range (fun x : p.1 => lengthNode m x.val) ∪
  Set.range (fun x : p.1 => tableNode m x.val) ∪
  (⋃ i : Stage κ, Set.range (fun f : Iio i → p.1 => sequenceNode m i fun a => (f a).val)) ∪
  Set.range (fun f : p.2 => shadow m f.val)

theorem grow_size (p : Pool κ) (h : Bounded p) : Fits κ (grow m p) := by
  apply Fits.plus m.unc.le _ (h.2.range _)
  apply Fits.plus m.unc.le
  · apply Fits.plus m.unc.le _ (h.1.range _)
    apply Fits.plus m.unc.le _ (h.1.range _)
    exact Fits.bunch m.unc.le h.1 _ (fun x => x.val.property.size.range _)
  exact Fits.lift_bunch m.unc.le (mk_ord_toType κ).le _ fun i =>
    (h.1.maps m (MeasureAt.initial i)).range _

variable (x : Node κ)

def expand (p : Pool κ) : Pool κ :=
  ({x} ∪ {topNode m.unc.le} ∪ (plain m).added p.1 ∪ grow m p,
   {ordNode m.unc.le} ∪ (pointwise m).added p.2 ∪ Set.range (fun a : p.1 => fun _ => a.val))

theorem expand_size (p : Pool κ) (h : Bounded p) : Bounded (expand m x p) := by
  have l := m.unc.le
  exact ⟨Fits.plus l (Fits.plus l (Fits.plus l (Fits.single l _) (Fits.single l _))
    ((plain m).size _ m h.1)) (grow_size m p h),
    Fits.plus l (Fits.plus l (Fits.single l _) ((pointwise m).size _ m h.2)) (h.1.range _)⟩

end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
