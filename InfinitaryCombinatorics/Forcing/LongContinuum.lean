import InfinitaryCombinatorics.Forcing.LongValues
import InfinitaryCombinatorics.Forcing.StemValues

/-! From the diagonal lower bound for domination to distinct real
names. At a long limit a union of local covers gives the upper bound. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal

variable {B : Type} [CompleteBooleanAlgebra B] {κ : Cardinal.{0}}

theorem DominatingValue.distinct
    (d : DominatingValue PartitionName PartitionName (leStar (B := B)) κ) :
    ∃ v : κ.ord.ToType → ℕ → ℕ → B, (∀ i, PartitionName (v i)) ∧
      ∀ i j, i < j → (⨅ n, relationValue (· = ·) (v j n) (v i n)) = ⊥ := by
  let I := κ.ord.ToType
  let X := {w : ℕ → ℕ → B // PartitionName w}
  have size : #I = κ := mk_ord_toType _
  have get (i : I) (a : ∀ j : I, j < i → X) :
      ∃ v : X, ∀ j (h : j < i), leStar v.val (a j h).val = ⊥ := by
    have small : #(Iio i) < κ :=
      (mk_Iio_lt i (by rw [size]; exact (Ordinal.type_toType _).symm)).trans_eq size
    obtain ⟨v,hv,e⟩ := d.2 _ small (fun j => (a j.val j.property).val)
      (fun j => (a j.val j.property).property)
    exact ⟨⟨v,hv⟩,fun j h => e ⟨j,h⟩⟩
  choose chooseReal h using get
  let f : I → X := wellFounded_lt.fix chooseReal
  refine ⟨fun i => (f i).val,fun i => (f i).property,fun i j ij => ?_⟩
  have eq : f j = chooseReal j (fun t _ => f t) := WellFounded.fix_eq _ _ _
  have miss : leStar (f j).val (f i).val = ⊥ := by
    rw [eq]
    exact h j (fun t _ => f t) i ij
  refine bot_unique (le_trans ?_ miss.le)
  exact le_iSup_of_le 0 (le_iInf fun n => le_iInf fun _ =>
    (iInf_le _ n).trans (le_iInf fun a => le_iInf fun b => le_iInf fun bad =>
      (iInf_le _ a).trans ((iInf_le _ b).trans (iInf_le _ (fun eq => bad (le_of_eq eq))))))

private theorem lift_eq {A : Type} [CompleteBooleanAlgebra A] (e : CompleteLatticeHom A B)
    (x y : ℕ → ℕ → A) :
    e (⨅ n, relationValue (· = ·) (x n) (y n)) =
      ⨅ n, relationValue (· = ·) (liftName e x n) (liftName e y n) := by
  simp only [relationValue,liftName,map_iInf,map_compl',map_inf]

namespace LongLimit
variable {I : Type} [LinearOrder I] {P : I → Type} [∀ i, Preorder (P i)]
  {e : ∀ i, CompleteLatticeHom (Completion (P i)) B}

theorem continuum_upper (h : LongLimit e) (reg : Order.cof I = #I)
    (proper : ∀ i, ProperOnClub (P i)) (size : ∀ i, #(P i) ≤ 𝔠) (big : 𝔠 ≤ #I) :
    ∃ F : Set (ℕ → ℕ → B), #F ≤ #I ∧ (∀ y ∈ F, PartitionName y) ∧
      ∀ x, PartitionName x → (⨆ y ∈ F, ⨅ n, relationValue (· = ·) (x n) (y n)) = ⊤ := by
  choose F count ok cover using fun i => ((proper i).continuum (size i)).2.2
  let U i := (fun v : ℕ → ℕ → Completion (P i) => liftName (e i) v) '' F i
  have small (i) : #(U i) ≤ #I := mk_image_le.trans ((count i).trans big)
  have bound : #(⋃ i, U i) ≤ #I := (mk_iUnion_le _).trans
    ((mul_le_mul_right (ciSup_le' small) _).trans_eq (mul_eq_self (h.unc.trans_eq reg).le))
  refine ⟨_,bound,?_,?_⟩
  · intro v hv
    obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp hv
    exact (ok i w hw).liftName _
  intro v hv
  obtain ⟨i,hi⟩ := h.reals (mk_nat.trans_lt h.unc) (fun _ => v) (fun _ => hv)
  obtain ⟨w,hw,eq⟩ := hi 0
  change liftName (e i) w = v at eq
  subst v
  have l := (congrArg (e i) (cover i w hw)).trans (map_top _)
  rw [map_iSup₂] at l
  refine top_unique (l.ge.trans (iSup_le fun x => iSup_le fun hx =>
    le_iSup_of_le (liftName (e i) x) (le_iSup_of_le (mem_iUnion.mpr ⟨i,x,hx,rfl⟩) ?_)))
  exact (lift_eq _ _ _).le

end LongLimit
end InfinitaryCombinatorics.Forcing
