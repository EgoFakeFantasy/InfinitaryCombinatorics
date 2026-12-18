import CantorFixed

/-! The non-splitters of one infinite real form a null set. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

theoremₛ either_null (hw : M.IsOmega w) (power : pow P w)
    (ha : Null_d pairs w P A) (hb : Null_d pairs w P B)
    (cover : ∀ x, M.mem x X → M.mem x A ∨ M.mem x B) : Null_d pairs w P X := by
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  obtain_dep ⟨q,hq⟩ := KP.exists_singleton kp A
  obtainₛ p,hp := ⟪{A,B}⟫
  have fq := ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty)
    (a := A) (Y := q) (fun y => (hq y).trans ⟨Or.inr,fun h => h.resolve_left (empty y)⟩)
  obtain_dep ⟨k,hk,size⟩ := ZF.finite_insert_l pairs zf hw fq (a := B) (Y := p)
    (fun y => (hp y).trans (or_congr (hq y).symm Iff.rfl))
  apply countable_union Z hw power (trans Z size (inc Z ((hw.isOrdinal kp).transitive.memberSubset hk)))
  · exact fun Y h => ((hp Y).mp h).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
  intro x hx
  exact (cover x hx).elim (fun h => ⟨A,(hp A).mpr (.inl rfl),h⟩)
    (fun h => ⟨B,(hp B).mpr (.inr rfl),h⟩)

variable (M : Structure.{u}) in
set_predicate Failures_d / failures_m (w P Y B) in M :=
  ⟪∀ x, x ∈ B ↔ x ∈ P ∧ ¬ split_sat_l(w,Y,x)⟫

/-- The exceptional set contains precisely the two tail behaviours. -/
theoremₛ failures (hw : M.IsOmega w) (power : pow P w) (inf : InfiniteReal_d M w Y) :
    ∃ B, Null_d pairs w P B ∧ Failures_d M w P Y B := by
  obtainₛ B,cut := ⟪x ∈ P | ¬ split_sat_l(w,Y,x)⟫
  obtainₛ A,zeros := ⟪x ∈ P | ∃ i ∈ w, ∀ j ∈ Y, i ∈ j → j ∉ x⟫
  obtainₛ C,ones := ⟪x ∈ P | ∃ i ∈ w, ∀ j ∈ Y, i ∈ j → j ∈ x⟫
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  refine ⟨B,either_null Z hw power (A := A) (B := C) ?_ ?_ ?_,cut⟩
  · apply tail_agreement Z hw power inf (b := o) (fun x h => ((zeros x).mp h).1)
    intro x hx
    obtain_dep ⟨_,i,hi,zero⟩ := (zeros x).mp hx
    exact ⟨i,hi,fun j hj ij => ⟨fun h => (empty j h).elim,fun h => (zero j hj ij h).elim⟩⟩
  · apply tail_agreement Z hw power inf (b := w) (fun x h => ((ones x).mp h).1)
    intro x hx
    obtain_dep ⟨_,i,hi,one⟩ := (ones x).mp hx
    exact ⟨i,hi,fun j hj ij => ⟨fun _ => one j hj ij,fun _ => inf.1 j hj⟩⟩
  intro x hx
  obtain ⟨xp,no⟩ := (cut x).mp hx
  apply Classical.byContradiction
  intro none
  apply no
  intro i hi
  constructor
  · apply Classical.byContradiction
    intro miss
    exact none (.inl ((zeros x).mpr ⟨xp,i,hi,fun j hj ij h => miss ⟨j,hj,ij,h⟩⟩))
  apply Classical.byContradiction
  intro miss
  exact none (.inr ((ones x).mpr ⟨xp,i,hi,fun j hj ij =>
    Classical.byContradiction fun h => miss ⟨j,hj,ij,h⟩⟩))

end CantorMass
end InfinitaryCombinatorics.CountableSupport
