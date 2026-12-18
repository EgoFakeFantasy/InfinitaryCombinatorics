import ConeBounds

/-! LCU at limit ordinals uses their cofinalities, including at singular cardinals. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Cones
open YesMetaZFC.SetTheory.Internal InternalRelation
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ξ₀ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
variable (M : Structure.{u}) in
set_predicate Line_d / line_m (γ E) in M :=
  ⟪∀ i ∈ γ, ∀ j ∈ γ, entry_sat_l(i,j,E) ↔ i = j ∨ i ∈ j⟫

variable (I : kpair_convention_l.Interpretation M) in
/-- Strict tails on an ordinal, without a regularity assumption. -/
set_predicate LCU_d / lcu_m (X Y R γ) in M using I :=
  ⟪∃ f, Formula.satisfies_isFunctionFromTo_iff(f,γ,X) ∧
    ∀ y ∈ Y, ∃ a ∈ γ, ∀ i ∈ γ, a ∈ i →
      ∀ x ∈ X, entry_sat_l(i,x,f) → ¬ entry_sat_l(x,y,R)⟫

include Z in
theoremₛ line_read (e : Line_d M γ E) (hi : M.mem i γ) (hj : M.mem j γ) :
    ent i j E ↔ i = j ∨ M.mem i j := by
  refine (e i hi j hj).trans (or_congr ?_ Iff.rfl)
  exact ⟨Z.1.eq_of_same_members i j,fun h _ => h ▸ Iff.rfl⟩

include Z in
theoremₛ line (γ : M.Domain) : ∃ E, Line_d M γ E := by
  obtainₛ E,_rel,law := ⟪i, j ∈ γ | i = j ∨ i ∈ j⟫ using pairs
  refine ⟨E,fun i hi j hj => (law i j).trans ?_⟩
  have eq : i = j ↔ ∀ x, M.mem x i ↔ M.mem x j :=
    ⟨fun h _ => h ▸ Iff.rfl,Z.1.eq_of_same_members i j⟩
  exact (show _ ↔ i = j ∨ M.mem i j from ⟨fun h => h.2.2,fun h => ⟨hi,hj,h⟩⟩).trans
    (or_congr eq Iff.rfl)

theoremₛ line_index (cf : M.IsCofinality pairs κ γ) (e : Line_d M γ E) :
    Index_d pairs γ E κ κ := by
  constructor
  · intro μ lt A sub size
    obtain_dep ⟨j,hj,high⟩ := (ZF.small_subset_bounded_l pairs zf cf sub lt size).exists_bound
    exact ⟨j,hj,fun i hi => (line_read Z e (sub i hi) hj).mpr (high i hi)⟩
  obtain_dep ⟨f,seq⟩ := cf.hasCofinalSequence
  have fn := seq.isIncreasing.1.1
  obtain_dep ⟨A,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.2.1 fn.2.2
  have co := seq.range_isCofinalSubset Z.1 ran
  have refl : card κ κ := ZF.exists_inclusionInjection zf pairs fun _ h => h
  refine ⟨A,small_range Z cf.1.1 refl fn.2.1 fn.2.2 ran,co.2.1,fun i hi => ?_⟩
  obtain_dep ⟨j,hj,ij⟩ := (co.2.2 i).mp hi
  exact ⟨j,hj,(e i hi j (co.2.1 j hj)).mpr (.inr ij)⟩

theoremₛ line_iff (lim : M.IsLimitOrdinal γ) (e : Line_d M γ E) :
    LCU_d pairs X Y R γ ↔ ∃ f, Escape_d pairs X Y R γ E f := by
  constructor
  · rintro ⟨f,hf,after⟩
    refine ⟨f,hf,fun y hy => ?_⟩
    obtain_dep ⟨a,ha,h⟩ := after y hy
    obtain_dep ⟨j,hj,aj⟩ := lim.2.2 a ha
    refine ⟨j,hj,fun i hi ji => h i hi ?_⟩
    rcases (line_read Z e hj hi).mp ji with eq | lt
    · exact eq ▸ aj
    exact (lim.1.mem hi).transitive j lt a aj
  rintro ⟨f,hf,after⟩
  refine ⟨f,hf,fun y hy => ?_⟩
  obtain_dep ⟨a,ha,h⟩ := after y hy
  exact ⟨a,ha,fun i hi ai => h i hi ((e a ha i hi).mpr (.inr ai))⟩

theoremₛ lcu_bounds (cf : M.IsCofinality pairs κ γ) (l : LCU_d pairs X Y R γ) :
    Unbounded_d pairs X Y R κ ∧ ∀ μ, M.mem μ κ → ¬ Dominates_d pairs X Y R μ := by
  obtain_dep ⟨E,e⟩ := line Z γ
  obtain_dep ⟨_,seq⟩ := cf.hasCofinalSequence
  obtain_dep ⟨_,h⟩ := (line_iff Z seq.1 e).mp l
  exact escape_bounds Z cf.1.1 cf.1.1 (line_index Z cf e) h

theoremₛ exact_of_lcu_cob (index : Index_d pairs D E b d)
    (cone : COB_d pairs X Y R D E) (left : M.IsCofinality pairs b α)
    (l : LCU_d pairs X Y R α) (right : M.IsCofinality pairs d β) (r : LCU_d pairs X Y R β) :
    Numbers_d pairs X Y R b d := by
  have h := cob_bounds Z left.1.1 right.1.1 index cone
  exact ⟨left.1,(lcu_bounds Z left l).1,h.1,right.1,h.2,(lcu_bounds Z right r).2⟩

end Cones
end InfinitaryCombinatorics.CountableSupport
