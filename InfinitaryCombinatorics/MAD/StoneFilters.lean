import InfinitaryCombinatorics.MAD.StoneProducts
import Mathlib.Order.PrimeIdeal

/-!
# Boolean characters and maximal proper order filters

The order dual turns a filter into an ideal. Its maximality implements
the ultrafilter condition on the original Boolean algebra. Under this
identification each coordinate of the subalgebra cover is restriction
of an ultrafilter to the corresponding subalgebra.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set OrderDual

variable {B : Type} [BooleanAlgebra B]

private theorem sup_bit (u v : Bool) : u ⊔ v = ⊤ ↔ u = ⊤ ∨ v = ⊤ := by
  cases u <;> cases v <;> decide

private theorem inf_bit (u v : Bool) : u ⊓ v = ⊤ ↔ u = ⊤ ∧ v = ⊤ := by
  cases u <;> cases v <;> decide

private theorem eq_bit {u v : Bool} (h : u = true ↔ v = true) : u = v := by
  cases u <;> cases v <;> simp_all

theorem mem_stoneCharacters_iff_maximal_filter {x : B → Bool} :
    x ∈ stoneCharacters B ↔
      ∃ F : Order.PFilter B, F.dual.IsMaximal ∧ ∀ b : B, b ∈ F ↔ x b = true := by
  constructor
  · rintro ⟨f,rfl⟩
    let H := {b | f b = ⊤}
    have hf : Order.IsPFilter H := by
      refine Order.IsPFilter.of_def ⟨⊤,f.map_top'⟩ ?_ ?_
      · intro a ha b hb
        refine ⟨a ⊓ b,?_,inf_le_left,inf_le_right⟩
        change f (a ⊓ b) = ⊤
        rw [map_inf]
        exact (inf_bit _ _).mpr ⟨ha,hb⟩
      intro a b ab ha
      have le : f a ≤ f b := inf_eq_left.mp (by rw [← map_inf,inf_eq_left.mpr ab])
      rw [show f a = ⊤ from ha] at le
      exact top_unique le
    let F := hf.toPFilter
    have : F.dual.IsProper := by
      apply Order.Ideal.isProper_of_notMem (p := toDual (⊥ : B))
      change f ⊥ ≠ ⊤
      rw [map_bot]
      exact bot_ne_top
    have : F.dual.IsPrime := by
      apply Order.Ideal.IsPrime.of_mem_or_mem
      intro a b h
      change f (ofDual a ⊔ ofDual b) = ⊤ at h
      rw [map_sup] at h
      exact (sup_bit _ _).mp h
    exact ⟨F,inferInstance,fun _ => Iff.rfl⟩
  rintro ⟨F,hm,bit⟩
  let : F.dual.IsMaximal := hm
  have prime : F.dual.IsPrime := inferInstance
  have sup (a b : B) : a ⊔ b ∈ F ↔ a ∈ F ∨ b ∈ F := by
    exact ⟨fun h => prime.mem_or_mem (x := toDual a) (y := toDual b) h,
      fun h => h.elim (Order.PFilter.mem_of_le le_sup_left) (Order.PFilter.mem_of_le le_sup_right)⟩
  have bot : (⊥ : B) ∉ F :=
    (Order.Ideal.isProper_iff_top_notMem (I := F.dual)).mp inferInstance
  have botval : x ⊥ = ⊥ := by
    cases hx : x ⊥ with
    | false => rfl
    | true => exact (bot ((bit ⊥).mpr hx)).elim
  let f : BoundedLatticeHom B Bool :=
    { toFun := x
      map_bot' := botval
      map_top' := (bit ⊤).mp Order.PFilter.top_mem
      map_inf' := fun a b => eq_bit <|
        (bit (a ⊓ b)).symm.trans (Order.PFilter.inf_mem_iff.trans
          ((and_congr (bit a) (bit b)).trans (inf_bit _ _).symm))
      map_sup' := fun a b => eq_bit <|
        (bit (a ⊔ b)).symm.trans ((sup a b).trans
          ((or_congr (bit a) (bit b)).trans (sup_bit _ _).symm)) }
  exact ⟨f,rfl⟩

namespace BooleanStone

noncomputable def ultrafilter (x : BooleanStone B) : Order.PFilter B :=
  (mem_stoneCharacters_iff_maximal_filter.mp x.property).choose

theorem ultrafilter_maximal (x : BooleanStone B) : (ultrafilter x).dual.IsMaximal :=
  (mem_stoneCharacters_iff_maximal_filter.mp x.property).choose_spec.1

theorem mem_ultrafilter (x : BooleanStone B) (b : B) :
    b ∈ ultrafilter x ↔ x.val b = true :=
  (mem_stoneCharacters_iff_maximal_filter.mp x.property).choose_spec.2 b

theorem ultrafilter_injective : Function.Injective (ultrafilter (B := B)) := by
  intro x y h
  apply Subtype.ext
  funext b
  apply eq_bit
  rw [← mem_ultrafilter,← mem_ultrafilter,h]

theorem exists_of_maximal (F : Order.PFilter B) (maximal : F.dual.IsMaximal) :
    ∃ x : BooleanStone B, ultrafilter x = F := by
  classical
  let u (b : B) := decide (b ∈ F)
  have bits (b : B) : b ∈ F ↔ u b = true := by simp [u]
  let x : BooleanStone B :=
    ⟨u,mem_stoneCharacters_iff_maximal_filter.mpr ⟨F,maximal,bits⟩⟩
  exact ⟨x,SetLike.ext fun b => (mem_ultrafilter x b).trans (bits b).symm⟩

/-- The induced map of Stone spaces is the trace of the ultrafilter. -/
theorem ultrafilter_restrict (A : BooleanSubalgebra B) (x : BooleanStone B) :
    (ultrafilter (restrict A x) : Set A) = Subtype.val ⁻¹' (ultrafilter x : Set B) := by
  ext a
  exact (mem_ultrafilter _ a).trans (mem_ultrafilter x a.val).symm

end BooleanStone
end InfinitaryCombinatorics.MADTheory
