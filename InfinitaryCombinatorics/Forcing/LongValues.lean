import InfinitaryCombinatorics.Forcing.LongReading
import InfinitaryCombinatorics.Forcing.RelativeBounding
import InfinitaryCombinatorics.Forcing.SmallSplitting

/-! Limit calculations for towers with bounded-stage reading. Successor
hypotheses quantify over all names from an earlier completion. These
lemmas do not assert properness or a chain condition for an iteration. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal

namespace LongLimit

variable {B I : Type} [CompleteBooleanAlgebra B] [LinearOrder I]
  {S : I → Type} [∀ i, CompleteBooleanAlgebra (S i)]
  {e : ∀ i, CompleteLatticeHom (S i) B}

omit [LinearOrder I] in
private theorem count {X : Type} {F : I → Set X} (unc : ℵ₀ < #I)
    (small : ∀ i, #(F i) ≤ #I) : #(⋃ i, F i) ≤ #I :=
  (mk_iUnion_le _).trans ((mul_le_mul_right (ciSup_le' small) _).trans_eq (mul_eq_self unc.le))

variable (h : LongLimit e)
include h

theorem dominating (reg : Order.cof I = #I)
    (early : ∀ i, ∃ F : Set (ℕ → ℕ → S i), #F ≤ #I ∧ (∀ v ∈ F, PartitionName v) ∧
      ∀ w, PartitionName w → (⨆ v ∈ F, leStar w v) = ⊤)
    (fresh : ∀ i, ∃ v : ℕ → ℕ → B, PartitionName v ∧
      ∀ w, PartitionName w → leStar v (liftName (e i) w) = ⊥) :
    DominatingValue PartitionName PartitionName (leStar (B := B)) #I := by
  choose F size ok dom using early
  let U i := (fun v : ℕ → ℕ → S i => liftName (e i) v) '' F i
  have small (i) : #(U i) ≤ #I := mk_image_le.trans (size i)
  refine ⟨⟨_,count (h.unc.trans_eq reg) small,?_,?_⟩,?_⟩
  · intro v hv
    obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp hv
    exact (ok i w hw).liftName _
  · intro v hv
    obtain ⟨i,hi⟩ := h.reals (mk_nat.trans_lt h.unc) (fun _ => v) (fun _ => hv)
    obtain ⟨w,hw,eq⟩ := hi 0
    change liftName (e i) w = v at eq
    subst v
    have l := (congrArg (e i) (dom i _ hw)).trans (map_top _)
    rw [map_iSup₂] at l
    exact top_unique (l.ge.trans (iSup_le fun x => iSup_le fun hx =>
      le_iSup_of_le (liftName (e i) x) (le_iSup_of_le
        (mem_iUnion.mpr ⟨i,x,hx,rfl⟩) (lift_leStar _ _ _).ge)))
  intro J lt f hf
  obtain ⟨i,hi⟩ := h.reals (lt.trans_eq reg.symm) f hf
  obtain ⟨v,hv,miss⟩ := fresh i
  refine ⟨v,hv,fun j => ?_⟩
  obtain ⟨w,hw,eq⟩ := hi j
  exact eq ▸ miss w hw

theorem bounding (reg : Order.cof I = #I)
    (fresh : ∀ i, ∃ v : ℕ → ℕ → B, PartitionName v ∧
      ∀ w, PartitionName w → leStar v (liftName (e i) w) = ⊥)
    (eventual : ∀ i, ∃ v : ℕ → ℕ → B, PartitionName v ∧
      ∀ w, PartitionName w → leStar (liftName (e i) w) v = ⊤) :
    BoundingValue PartitionName PartitionName (leStar (B := B)) #I := by
  choose g ok miss using fresh
  refine ⟨⟨range g,mk_range_le,forall_mem_range.mpr ok,?_⟩,?_⟩
  · intro v hv
    obtain ⟨i,hi⟩ := h.reals (mk_nat.trans_lt h.unc) (fun _ => v) (fun _ => hv)
    obtain ⟨w,hw,eq⟩ := hi 0
    change liftName (e i) w = v at eq
    subst v
    exact bot_unique ((iInf_le_of_le (g i) (iInf_le _ (mem_range_self i))).trans_eq
      (miss i _ hw))
  intro J lt f hf
  obtain ⟨i,hi⟩ := h.reals (lt.trans_eq reg.symm) f hf
  obtain ⟨v,hv,dom⟩ := eventual i
  refine ⟨v,hv,fun j => ?_⟩
  obtain ⟨w,hw,eq⟩ := hi j
  exact eq ▸ dom w hw

theorem splitting (reg : Order.cof I = #I)
    (early : ∀ i, ∃ F : Set (ℕ → S i), #F ≤ #I ∧
      ∀ w, InfiniteName w → (⨆ v ∈ F, splits w v) = ⊤)
    (fresh : ∀ i, ∃ v : ℕ → B, InfiniteName v ∧
      ∀ w, splits v (e i ∘ w) = ⊥) :
    DominatingValue InfiniteName (fun _ => True) (splits (B := B)) #I := by
  choose F size dom using early
  let U i := (fun v : ℕ → S i => e i ∘ v) '' F i
  have small (i) : #(U i) ≤ #I := mk_image_le.trans (size i)
  refine ⟨⟨_,count (h.unc.trans_eq reg) small,fun _ _ => trivial,?_⟩,?_⟩
  · intro v hv
    obtain ⟨i,hi⟩ := h.collect (mk_nat.trans_lt h.unc) (fun _ => v)
    choose w eq using hi 0
    have hw : InfiniteName w := by
      intro k
      apply h.injective i
      rw [map_iSup₂,map_top]
      simpa only [eq] using hv k
    have tr (x : ℕ → S i) : e i (splits w x) = splits v (e i ∘ x) := by
      simp only [splits,infiniteValue,map_iInf,map_iSup,map_inf,map_compl',Function.comp_apply,eq]
    have l := (congrArg (e i) (dom i _ hw)).trans (map_top _)
    rw [map_iSup₂] at l
    exact top_unique (l.ge.trans (iSup_le fun x => iSup_le fun hx =>
      le_iSup_of_le (e i ∘ x) (le_iSup_of_le (mem_iUnion.mpr ⟨i,x,hx,rfl⟩) (tr x).le)))
  intro J lt f _
  obtain ⟨i,hi⟩ := h.collect (lt.trans_eq reg.symm) f
  obtain ⟨v,hv,miss⟩ := fresh i
  refine ⟨v,hv,fun j => ?_⟩
  choose w eq using hi j
  have same : e i ∘ w = f j := funext eq
  exact same ▸ miss w

end LongLimit
end InfinitaryCombinatorics.Forcing
