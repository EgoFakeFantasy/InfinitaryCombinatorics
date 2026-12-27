import Formalizations.CHBracket.HullOrders

/-!
# Union and choice in the transitive part

To reflect choice, trim a transversal to the union of its family.
The trimmed set belongs to H(κ⁺), so a single unary request suffices.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Measurables
open YesMetaZFC.SetTheory.LargeCardinal
open InfinitaryCombinatorics.CountableSupport (pairing)
open Alternating Alternating.Pool
variable {S : Structure.{1}} {κ U D J w A B R F E H T K G N X Y V W P C O
  a b c d e f g h i j k m n p q r s t u v x y z η μ χ δ ν α β γ : S.Domain}

set_predicate Select_d / hullSelect_m (A B) in S :=
  ⟪∀ x ∈ A, ∃ y ∈ x, y ∈ B ∧ ∀ z ∈ x, z ∈ B → Formula.satisfies_extensionalEq_iff_eq(z,y)⟫

def DisjointFamily (S : Structure.{1}) (A : S.Domain) :=
  (∀ x, S.mem x A → ∃ y, S.mem y x) ∧
  ∀ x, S.mem x A → ∀ y, S.mem y A → x ≠ y → ¬ ∃ z, S.mem z x ∧ S.mem z y

theorem choice_at (e : Extensional S) : S.SatisfiesSentence Axioms.choice ↔
    ∀ A, DisjointFamily S A → ∃ B, Select_d (S := S) A B := by
  rw [Object.at_env _ S.nonempty.some]
  simp only [Axioms.choice, Sentence.ofFormula, Formula.satisfies_forall_iff,
    Formula.satisfies_forallMem_iff, Formula.satisfies_exists_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_conj_iff, Formula.extensionalNe, Formula.satisfies_neg_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq e,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
  refine forall_congr' fun A => imp_congr_right fun _ => exists_congr fun B =>
    forall_congr' fun x => imp_congr_right fun _ => exists_congr fun y => ?_
  exact ⟨fun ⟨⟨a,b⟩,k⟩ => ⟨b,a,fun _ l d => k _ ⟨d,l⟩⟩,
    fun ⟨b,a,k⟩ => ⟨⟨a,b⟩,fun _ l => k _ l.2 l.1⟩⟩

namespace Layer
variable {M : Scale (S := S) κ} (L : Layer M)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ
include L

theorem joined (a : S.mem A L.H) : ∃ B, S.mem B L.H ∧ S.IsUnionOf B A := by
  obtain ⟨B,b,h⟩ := M.join (L.bound _ a) (fun x m => L.bound _ (L.tr _ a x m))
  refine ⟨B,L.close _ ?_ b,h⟩
  intro y u
  obtain ⟨x,m,l⟩ := (h _).mp u
  exact L.tr _ (L.tr _ a _ m) _ l

theorem select (a : S.mem A L.H) (h : DisjointFamily S A) :
    ∃ B, S.mem B L.H ∧ Select_d (S := S) A B := by
  obtain ⟨D,t⟩ := (choice_at M.zfc.1).mp (M.zfc.2 _ .choice) _ h
  obtain ⟨U,u,e⟩ := L.joined a
  obtain ⟨B,b⟩ := KP.intersection_exists_d M.kp D U
  refine ⟨B,L.subset (fun _ m => ((b _).mp m).2) u,fun x m => ?_⟩
  obtain ⟨y,i,j,k⟩ := t x m
  exact ⟨y,i,(b _).mpr ⟨j,(e _).mpr ⟨x,m,i⟩⟩,fun _ l d => k _ l ((b _).mp d).1⟩

theorem joins : Enforce M L.X (Request L.X (fun x _ z => S.mem z L.H ∧ S.IsUnionOf z x)) := by
  have zf := M.zf
  let H := L.H
  apply request_of_table M
  intro B
  obtainₛ T, e := ⟪t ∈ B | ∃ p z, kpair0_sat_l(t,p,z) ∧
    ∃ x y, kpair0_sat_l(p,x,y) ∧ z ∈ H ∧ Formula.satisfies_isUnion_iff(z,x)⟫
  exact ⟨T,e⟩

theorem choices : Enforce M L.X (Request L.X (fun x _ z => S.mem z L.H ∧ Select_d (S := S) x z)) := by
  have zf := M.zf
  let H := L.H
  apply request_of_table M
  intro B
  obtainₛ T, e := ⟪t ∈ B | ∃ p z, kpair0_sat_l(t,p,z) ∧
    ∃ x y, kpair0_sat_l(p,x,y) ∧ z ∈ H ∧ hullSelect_sat_l(x,z)⟫
  exact ⟨T,e⟩

end Layer

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
