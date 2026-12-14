import InfinitaryCombinatorics.Forcing.RelativeGood
import InfinitaryCombinatorics.Forcing.TailFamilies

/-! Transport strong families and lower bounds for dominating numbers
over intermediate algebras. The target cardinal for the lower bound
can be singular above the goodness threshold. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {A B : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
  {e : CompleteLatticeHom A B} {I : Type} {D E : ℕ → Type} {R : ∀ n, D n → E n → Prop}
  {θ κ : Cardinal}

theorem RelativeGood.strong (g : RelativeGood R θ e) (reg : θ.IsRegular)
    {v : I → ∀ n, D n → A} (hv : ∀ i, PartitionName (v i))
    (few : ∀ w, PartitionName w → #{i | tailValue R (v i) w ≠ ⊥} < θ)
    (w : ∀ n, E n → B) (hw : PartitionName w) :
    #{i | tailValue R (liftName e (v i)) w ≠ ⊥} < θ := by
  obtain ⟨H,_,small,ok,test⟩ := g w hw
  let U (y : H) := {i | tailValue R (v i) y.val ≠ ⊥}
  have size : #(⋃ y, U y) < θ :=
    (card_iUnion_lt_iff_forall_of_isRegular reg small).mpr fun y => few _ (ok _ y.property)
  refine lt_of_le_of_lt (mk_le_mk_of_subset ?_) size
  intro i hi
  by_contra miss
  apply hi
  refine bot_unique ((test _ (hv i)).trans_eq ?_)
  rw [map_iSup₂]
  refine iSup_eq_bot.mpr fun y => iSup_eq_bot.mpr fun hy => ?_
  have z : tailValue R (v i) y = ⊥ :=
    Classical.byContradiction fun ne => miss (mem_iUnion.mpr ⟨⟨y,hy⟩,ne⟩)
  rw [z,map_bot]

theorem RelativeGood.dominating_lower (g : RelativeGood R θ e) (reg : θ.IsRegular)
    (le : θ ≤ κ) (lower : ∀ J : Type, #J < κ → ∀ f : J → ∀ n, E n → A,
      (∀ j, PartitionName (f j)) →
      ∃ x, PartitionName x ∧ ∀ j, tailValue R x (f j) = ⊥)
    (J : Type) (lt : #J < κ) (f : J → ∀ n, E n → B) (hf : ∀ j, PartitionName (f j)) :
    ∃ x, PartitionName x ∧ ∀ j, tailValue R x (f j) = ⊥ := by
  choose H _ size ok test using fun j => g _ (hf j)
  have small : #(⋃ j, H j) < κ := by
    rcases le.eq_or_lt with eq | gap
    · subst κ
      exact (card_iUnion_lt_iff_forall_of_isRegular reg lt).mpr size
    exact SmallUnions.uniform lt (reg.aleph0_le.trans gap.le) H gap (fun j => (size j).le)
  have valid (y : ↥(⋃ j, H j)) : PartitionName y.val := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp y.property
    exact ok j _ hj
  obtain ⟨x,hx,miss⟩ := lower _ small Subtype.val valid
  refine ⟨_,hx.liftName e,fun j => bot_unique ((test j _ hx).trans_eq ?_)⟩
  have zero : (⨆ y ∈ H j, tailValue R x y) = ⊥ :=
    iSup_eq_bot.mpr fun y => iSup_eq_bot.mpr fun hy => miss ⟨y,mem_iUnion_of_mem j hy⟩
  rw [zero,map_bot]

theorem RelativeGood.tail_values [∀ n, Countable (E n)] (g : RelativeGood R ℵ₁ e)
    {h : ℕ → ℕ} (fit : Fits R h) (grow : ∀ i, ∃ k, ∀ n ≥ k, i < h n)
    {v : I → ∀ n, D n → A} (hv : ∀ i, PartitionName (v i))
    (few : ∀ w, PartitionName w → {i | tailValue R (v i) w ≠ ⊥}.Countable)
    (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) (count : #(ℕ → B) ≤ #I) :
    BoundingValue PartitionName PartitionName (tailValue (B := B) R) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (tailValue (B := B) R) #I := by
  have cnt (w) (hw : PartitionName w) :
      {i | tailValue R (liftName e (v i)) w ≠ ⊥}.Countable :=
    le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp
      (g.strong isRegular_aleph_one hv (fun y hy =>
        lt_aleph_one_iff.mpr (le_aleph0_iff_set_countable.mpr (few y hy))) w hw))
  exact ⟨tail_unbounded_family fit grow _ (fun i => (hv i).liftName e) cnt big,
    tail_dominating_of_family fit grow _ (fun i => (hv i).liftName e) cnt big pow count⟩


end InfinitaryCombinatorics.Forcing
