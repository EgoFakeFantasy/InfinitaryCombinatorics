import Formalizations.CHBracket.HullSteps

/-!
# Building the chain by transfinite dependent choice

The recursion is internal to the model and uses the tower construction
of the countable support library. Each new level takes the union of
the preceding levels together with the seed, then applies the rules.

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
variable {S : Structure.{1}} {κ U D J w A B R F E H T L K G Q N X Y V W P C O
  a b c d e f g h i j k l m n p q r s t u v x y z η μ χ δ ν α β γ : S.Domain}

open InfinitaryCombinatorics.CountableSupport

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Step_d / hullStep_m (κ X R U F B) in S using I :=
  ⟪∃ i, Formula.satisfies_isDomain_iff(i,F) ∧
    (U ⊆ B ∧ B ⊆ X ∧ Formula.satisfies_cardinalLessOrEqual_iff(B,κ)) ∧
    ∀ j A, rd_entry0_sat_l(j,A,F) → hullNext_sat_l(κ,X,R,A,B)⟫

variable (M : Scale (S := S) κ)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ
local notation "seq" => fun F i => S.IsSetFunction I F ∧ S.IsDomainOf I i F
include M

theorem chain_union (sm : size i κ) (s : seq F i)
    (a : ∀ j A, Rd_entry_d j A F → S.MemberSubset A X ∧ size A κ) :
    ∃ N, S.MemberSubset N X ∧ size N κ ∧
      ∀ x, S.mem x N ↔ ∃ j A, Rd_entry_d j A F ∧ S.mem x A := by
  obtain ⟨D,t⟩ := ZF.exists_range_of_setFunction M.zf I s.1 s.2
  have f : S.IsSetFunctionFromTo I F i D := by
    refine ⟨s.1,s.2,fun j m => ?_⟩
    obtain ⟨A,u⟩ := (s.2 _).mp m
    exact ⟨A,(t _).mpr ⟨j,u⟩,u⟩
  have b : size D κ := by
    apply ZF.ordinal_image_bound_l I M.zf M.ord sm f
    intro A m
    obtain ⟨j,d⟩ := (t _).mp m
    exact ⟨_,f.input_mem_of_pairMember d,d⟩
  obtain ⟨N,n,e⟩ := M.join b (fun _ m => (a _ _ ((t _).mp m).choose_spec).2)
  refine ⟨N,?_,n,fun x => (e _).trans ?_⟩
  · intro x m
    obtain ⟨A,u,v⟩ := (e _).mp m
    exact (a _ _ ((t _).mp u).choose_spec).1 _ v
  constructor
  · rintro ⟨A,m,d⟩
    obtain ⟨j,u⟩ := (t _).mp m
    exact ⟨j,A,u,d⟩
  exact fun ⟨j,A,u,d⟩ => ⟨A,(t _).mpr ⟨j,u⟩,d⟩

theorem chain (r : Affordable M X R) (a : S.MemberSubset U X) (b : size U κ) :
    ∃ F, (seq F κ) ∧
      (∀ i A, Rd_entry_d i A F → S.MemberSubset U A ∧ S.MemberSubset A X ∧ size A κ) ∧
      ∀ i j A B, S.mem i j → Rd_entry_d i A F → Rd_entry_d j B F → Next_d I κ X R A B := by
  let ρ := ((((⟨Fin.elim0,fun _ => κ⟩ : Env S 0).push κ).push X).push R).push U
  let φ : BinarySchema 4 := {
    code := closedₛ hullStep_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read F B : φ.denote ρ F B ↔ Step_d I κ X R U F B :=
    readₛ hullStep_sat_l I M.zfc.1 ((ρ.push F).push B) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest
  let Q (_ A : S.Domain) := S.MemberSubset U A ∧ S.MemberSubset A X ∧ size A κ
  let J (_ _ : S.Domain) := Next_d I κ X R
  apply Characteristics.Towers.build M.zfc M.hw M.ord Q J φ ρ read
  intro i F hi s h _
  obtain ⟨N,n,l,e⟩ := chain_union M (ZF.exists_inclusionInjection M.zf I (M.ord.transitive _ hi))
    s (fun _ _ t => (h _ _ t).2)
  obtain ⟨A,t,d⟩ := M.binary b l
  have sub : S.MemberSubset A X := fun _ y => ((d _).mp y).elim (a _) (n _)
  obtain ⟨B,m,p,c⟩ := advance M r sub t
  exact ⟨B,⟨fun _ k => c.1 _ ((d _).mpr (.inl k)),m,p⟩,fun j x y =>
    advance_sub M (fun _ u => (d _).mpr (.inr ((e _).mpr ⟨j,x,y,u⟩))) c⟩

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
