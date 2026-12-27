import Formalizations.CHBracket.JointClosure

/-!
# Keeping both sets of witnesses small

Free variables need countably many arguments. The measurable cardinal
bounds the number of all such lists, including lists of representatives.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal Filter
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
namespace Reflection
variable {κ : Cardinal.{0}} {m : MeasureAt κ} {n : ℕ}

structure Ops (T : Type 1) where
  d : T → T → T
  p : ∀ {n : ℕ}, Formula 1 (n+1) → (Fin n → T) → (ℕ → T) → T

def plain (m : MeasureAt κ) : Ops (Node κ) := ⟨diff m.unc.le,fun φ b f => pick m.unc.le φ b f⟩
def pointwise (m : MeasureAt κ) : Ops (Stream κ) :=
  ⟨fun a b i => diff m.unc.le (a i) (b i),
   fun φ b f i => pick m.unc.le φ (fun k => b k i) (fun k => f k i)⟩

namespace Ops
variable {T : Type 1} (o : Ops T) (s : Set T)

def added : Set T :=
  Set.range (fun w : s × s => o.d w.1.val w.2.val) ∪
    ⋃ n : ℕ, ⋃ φ : Formula 1 (n+1), Set.range
      (fun w : (Fin n → s) × (ℕ → s) =>
        o.p φ (fun k => (w.1 k).val) (fun k => (w.2 k).val))

theorem added_d {a b : T} (ha : a ∈ s) (hb : b ∈ s) : o.d a b ∈ o.added s :=
  .inl ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩

theorem added_p (φ : Formula 1 (n+1)) {b : Fin n → T} {f : ℕ → T}
    (hb : ∀ k, b k ∈ s) (hf : ∀ k, f k ∈ s) : o.p φ b f ∈ o.added s :=
  .inr (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨φ,⟨(fun k => ⟨_,hb k⟩,fun k => ⟨_,hf k⟩),rfl⟩⟩⟩)

theorem size (m : MeasureAt κ) (h : Fits κ s) : Fits κ (o.added s) := by
  apply Fits.plus m.unc.le ((Fits.cross m.unc.le h h).range _)
  refine Fits.lift_bunch m.unc.le (mk_le_aleph0.trans m.unc.le) _ fun n => ?_
  let c := formula_count (n+1)
  refine Fits.lift_bunch m.unc.le (mk_le_aleph0.trans m.unc.le) _ fun _ => ?_
  exact (Fits.cross m.unc.le (h.maps m (mk_le_aleph0.trans_lt m.unc))
    (h.maps m (mk_le_aleph0.trans_lt m.unc))).range _

structure Closed : Prop where
  sep : ∀ a ∈ s, ∀ b ∈ s, o.d a b ∈ s
  all : ∀ {n} (φ : Formula 1 (n+1)) (b : Fin n → T) (f : ℕ → T),
    (∀ i, b i ∈ s) → (∀ i, f i ∈ s) → o.p φ b f ∈ s

theorem closed (m : MeasureAt κ)
    (h : ∀ {Y : Type}, #Y < κ → ∀ f : Y → T, (∀ y, f y ∈ s) →
      ∃ t : Set T, (∀ y, f y ∈ t) ∧ o.added t ⊆ s) : o.Closed s := by
  constructor
  · intro a ha b hb
    obtain ⟨t,u,v⟩ := h (mk_le_aleph0.trans_lt m.unc) (fun i : Bool => if i then a else b)
      (fun i => by cases i <;> assumption)
    exact v (o.added_d t (u true) (u false))
  intro n φ b f hb hf
  obtain ⟨t,u,v⟩ := h (mk_le_aleph0.trans_lt m.unc) (Sum.elim b f)
    (by rintro (i|i); exact hb i; exact hf i)
  exact v (o.added_p t φ (fun i => u (.inl i)) (fun i => u (.inr i)))

end Ops
end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
