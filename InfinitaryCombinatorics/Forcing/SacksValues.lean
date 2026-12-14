import InfinitaryCombinatorics.Forcing.SacksCodes
import InfinitaryCombinatorics.Forcing.SacksCover
import InfinitaryCombinatorics.Forcing.SacksReal
import InfinitaryCombinatorics.Forcing.SmallCCC

/-! Bounding plus ground CH suffices for the two Baire values
even when no ground real globally bounds a given name. For the
continuum, use local codes and preservation separately. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B : Type} [CompleteBooleanAlgebra B]

theorem OmegaBounding.ch_values (h : OmegaBounding B) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    BoundingValue PartitionName PartitionName (leStar (B := B)) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (leStar (B := B)) ℵ₁ := by
  let F : Set (ℕ → ℕ) := univ
  have size : #(checkName B '' F) ≤ ℵ₁ := by
    refine mk_image_le.trans ?_
    simp only [F,mk_univ,mk_arrow,lift_id,mk_nat,aleph0_power_aleph0,ch,le_refl]
  have valid : ∀ v ∈ checkName B '' F, PartitionName v := by
    rintro _ ⟨x,_,rfl⟩
    exact check_partition x
  refine ⟨⟨⟨_,size,valid,?_⟩,fun _ s => small_bounded s⟩,
    ⟨⟨_,size,valid,?_⟩,fun _ s => small_not_dominating s⟩⟩
  · intro w hw
    have hu : Relational.Unbounded EventuallyLE F := by
      rintro ⟨y,bound⟩
      obtain ⟨n,l⟩ := bound (fun i => y i + 1) (mem_univ _)
      exact Nat.not_succ_le_self _ (l n le_rfl)
    refine bot_unique (le_trans ?_ (h.unbounded hu hw).le)
    exact le_iInf fun x => le_iInf fun hx =>
      (iInf_le _ _).trans (iInf_le _ (mem_image_of_mem _ hx))
  · intro w hw
    have dom := h.dominating (F := F) (fun x => ⟨x,mem_univ x,0,fun _ _ => le_rfl⟩) w hw
    exact top_unique (dom.ge.trans (iSup_le fun x => iSup_le fun hx =>
      le_iSup_of_le _ (le_iSup_of_le (mem_image_of_mem _ hx) le_rfl)))

namespace Sacks

theorem ch_values (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    BoundingValue PartitionName PartitionName (leStar (B := Algebra)) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (leStar (B := Algebra)) ℵ₁ :=
  bounding.ch_values ch

theorem ground_distinct (x y : ℕ → ℕ) (ne : x ≠ y) :
    (⨅ n, relationValue (· = ·) (checkName Algebra x n) (checkName Algebra y n)) = ⊥ := by
  by_contra pos
  exact ne (funext fun n => relationValue.decide (R := (· = ·))
    (v := checkName Algebra x n) (w := checkName Algebra y n)
    pos (by simp [checkName]) (by simp [checkName]) (iInf_le _ n))

theorem ch_continuum (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    (∀ v : ℕ → (ℕ → ℕ) → Algebra, PartitionName v → (⨅ x, ⨆ i, v i x) = ⊥) ∧
    (∀ x y : ℕ → ℕ, x ≠ y →
      (⨅ n, relationValue (· = ·) (checkName Algebra x n) (checkName Algebra y n)) = ⊥) ∧
    ∃ F : Set (ℕ → ℕ → Algebra), #F ≤ ℵ₁ ∧ (∀ y ∈ F, PartitionName y) ∧
      ∀ x, PartitionName x → (⨆ y ∈ F, ⨅ n, relationValue (· = ·) (x n) (y n)) = ⊤ := by
  obtain ⟨F,small,valid,hit⟩ := name_cover
  refine ⟨fun _ hv => no_collapse hv ?_,ground_distinct,F,small.trans_eq ch,valid,hit⟩
  rw [mk_arrow,lift_id,mk_nat,aleph0_power_aleph0]
  exact aleph0_lt_continuum

end Sacks

end InfinitaryCombinatorics.Forcing
