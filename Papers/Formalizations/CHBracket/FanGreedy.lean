import Formalizations.CHBracket.AlternatingRule

/-!
# Distinct representatives for a finite list of large sets

The hypotheses suffice even when some lists contain elements in common.
Both the index set and the selecting injection belong to the model.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
open InfinitaryCombinatorics.CountableSupport.BinaryTree
namespace Fan
variable {w U T L E F G D H K I₀ p q r s t u v x y z n m l k i j a b : S.Domain}
local_alias "perf" => Perfect_d pairs w B T p

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Partial_d / partial_m (D T R X) in S using I :=
  ⟪X ⊆ D → ∃ F, Formula.satisfies_isInjectionFromTo_iff(F,X,T) ∧
    ∀ x t, rd_entry0_sat_l(x,t,F) → rd_entry0_sat_l(x,t,R)⟫

include Z

theoremₛ bounded_range (f : S.IsSetFunctionFromTo pairs F X T)
    (a : S.MemberSubset X D) :
    ∃ H, S.CardinalLessOrEqual pairs H D ∧ (∀ x y, Rd_entry_d x y F → S.mem y H) := by
  obtain ⟨H,h⟩ := ZF.exists_range_of_setFunction zf pairs f.1 f.2.1
  let ρ := (Definable.nilEnv F).push F
  let φ : BinarySchema 1 := { code := closedₛ rd_entry0_m (.bound 0) (.bound 1) (.bound 2) }
  have read y x : φ.denote ρ y x ↔ Rd_entry_d x y F :=
    readₛ rd_entry0_sat_l Z.1 ((ρ.push y).push x) (.bound 0) (.bound 1) (.bound 2)
  obtain ⟨G,g,l⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := H) (Y := D) (by
    intro y m
    obtain ⟨x,u⟩ := (h _).mp m
    exact ⟨x,a _ (f.input_mem_of_pairMember u),(read _ _).mpr u⟩)
  exact ⟨H,⟨G,g,fun _ _ _ i j => f.1.2 _ _ _ ((read _ _).mp (l _ _ i))
    ((read _ _).mp (l _ _ j))⟩,fun _ _ e => (h _).mpr ⟨_,e⟩⟩

theoremₛ append (f : S.IsSetInjectionFromTo pairs F X T) (n : ¬ S.mem a X)
    (b' : S.mem b T) (fresh : ∀ x, ¬ Rd_entry_d x b F)
    (add : ∀ x, S.mem x Y ↔ S.mem x X ∨ x = a) :
    ∃ G, S.IsSetInjectionFromTo pairs G Y T ∧
      ∀ x y, Rd_entry_d x y G → Rd_entry_d x y F ∨ (x = a ∧ y = b) := by
  obtainₛ G, g, l := ⟪x ∈ Y ↦ y ∈ T | rd_entry0_sat_l(x,y,F) ∨ (x = a ∧ y = b)⟫ using pairs
  case total =>
    intro x h
    rcases (add _).mp h with u|rfl
    · obtain ⟨y,_,e⟩ := f.1.2.2 x u
      exact ⟨y,.inl e⟩
    exact ⟨b,.inr ⟨rfl,rfl⟩⟩
  case bound =>
    rintro x y _ (i|⟨_,rfl⟩)
    · exact f.1.output_mem_of_pairMember i
    exact b'
  case unique =>
    rintro x _ r t (i|⟨rfl,rfl⟩) (j|⟨e,rfl⟩)
    · exact f.1.1.2 _ _ _ i j
    · exact (n (e ▸ f.1.input_mem_of_pairMember i)).elim
    · exact (n (f.1.input_mem_of_pairMember j)).elim
    rfl
  have law x y (e : Rd_entry_d x y G) := ((l x y).mp e).2
  refine ⟨G,⟨g,?_⟩,law⟩
  intro x y t i j
  rcases law _ _ i with u|⟨rfl,rfl⟩ <;> rcases law _ _ j with v|⟨rfl,e⟩
  · exact f.2 _ _ _ u v
  · exact (fresh _ (e ▸ u)).elim
  · exact (fresh _ v).elim
  rfl


theoremₛ greedy (hw : S.IsOmega w) (small : Finite_d pairs w D)
    (fresh : ∀ x, S.mem x D → ∀ H, S.CardinalLessOrEqual pairs H D →
      ∃ t, S.mem t T ∧ Rd_entry_d x t R ∧ ¬ S.mem t H) :
    ∃ F, S.IsSetInjectionFromTo pairs F D T ∧
      ∀ x t, Rd_entry_d x t F → Rd_entry_d x t R := by
  let ρ := (((Definable.nilEnv D).push D).push T).push R
  let φ : UnarySchema 3 := { code := closedₛ partial_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read X : φ.denote ρ X ↔ Partial_d pairs D T R X :=
    readₛ partial_sat_l pairs Z.1 (ρ.push X) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices φ.denote ρ D from (read _).mp this (fun _ e => e)
  apply ZF.finite_ind_l pairs zf hw φ ρ _ _ D small
  · intro O a
    have f : S.IsSetFunctionFromTo pairs O O T :=
      YesMetaZFC.SetTheory.Descriptive.ds_empty_fun_l pairs a
    exact (read _).mpr fun _ => ⟨O,⟨f,fun _ _ _ i _ =>
      (a _ (f.input_mem_of_pairMember i)).elim⟩,fun _ _ i =>
      (a _ (f.input_mem_of_pairMember i)).elim⟩
  intro X x Y _ ih add
  apply (read _).mpr
  intro v
  have sub : S.MemberSubset X D := fun _ k => v _ ((add _).mpr (.inl k))
  obtain ⟨F,f,l⟩ := (read _).mp ih sub
  by_cases n : S.mem x X
  · have e := Z.1.eq_of_same_members Y X (fun i => (add _).trans
      ⟨fun h => h.elim id (fun w => w.symm ▸ n),Or.inl⟩)
    exact e.symm ▸ (show ∃ F, S.IsSetInjectionFromTo pairs F X T ∧
      ∀ i t, Rd_entry_d i t F → Rd_entry_d i t R from ⟨F,f,l⟩)
  obtain ⟨H,r,b⟩ := bounded_range Z f.1 sub
  obtain ⟨t,m,k,u⟩ := fresh x (v _ ((add _).mpr (.inr rfl))) H r
  obtain ⟨G,g,p⟩ := append Z f n m (fun _ q => u (b _ _ q)) add
  refine ⟨G,g,fun i y a => ?_⟩
  rcases p _ _ a with q|⟨rfl,rfl⟩
  · exact l _ _ q
  exact k

end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
