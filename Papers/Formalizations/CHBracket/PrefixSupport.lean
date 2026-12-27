import Formalizations.CHBracket.MixedOpenTests

/-!
# One initial segment containing any small stock of conditions

The bound works simultaneously for all later stages below the final
length. No enumeration in the ambient Lean universe is required.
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

set_predicate Appears_d / appears_m (F p i) in S :=
  ⟪∃ B, rd_entry0_sat_l(i,B,F) ∧ p ∈ B⟫

namespace Run
variable {κ : S.Domain} (P : Run S κ)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

variable {γ α β B R C T D V Y : S.Domain}

theorem contain_small (lt : Inaccessible_d I κ) (h : P.Row κ D V)
    (v : S.MemberSubset Y D) (s : SmallSet_d I κ Y) :
    ∃ γ, S.mem γ κ ∧ ∀ α, S.mem α κ → S.MemberSubset γ α →
      ∀ B R, P.Row α B R → S.MemberSubset Y B := by
  let ρ := (Definable.nilEnv P.F).push P.F
  let φ : BinarySchema 1 := { code := closedₛ appears_m (.bound 2) (.bound 1) .newest }
  have read p i : φ.denote ρ p i ↔ Appears_d (S := S) P.F p i :=
    readₛ appears_sat_l P.z.1 ((ρ.push p).push i) (.bound 2) (.bound 1) .newest
  obtain ⟨f,fn,law⟩ := ZFC.uniformize_formula_l I P.z φ ρ (X := Y) (Y := κ) (by
    intro p m
    obtain ⟨i,B,t,u,j⟩ := P.early lt h (v _ m)
    exact ⟨_,t,(read _ _).mpr ⟨B,u,j⟩⟩)
  obtain ⟨L,r⟩ := ZF.exists_range_of_setFunction (ZFC.models_zf_l P.z) I fn.1 fn.2.1
  obtain ⟨i,t,k⟩ := SmallSet_d.image P.z P.ordinal s fn.1 fn.2.1 r
  have l : S.MemberSubset L κ := fun _ m => fn.output_mem_of_pairMember ((r _).mp m).choose_spec
  obtain ⟨γ,a,u⟩ := regular_cut P.z lt.2.1 t l k
  refine ⟨γ,a,fun α b z B R w p m => ?_⟩
  obtain ⟨i,_,e⟩ := fn.2.2 _ m
  obtain ⟨C,c,o⟩ := (read _ _).mp (law p i e)
  obtain ⟨T,g⟩ := (P.it.1.relations.2.2 i).mp ((P.it.1.conditions.2.2 i).mpr ⟨C,c⟩)
  have j := z _ (u _ ((r _).mpr ⟨p,e⟩))
  exact (P.linked ⟨c,g⟩ w ((P.ordinal.mem b).transitive.memberSubset j)).mem p o

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
