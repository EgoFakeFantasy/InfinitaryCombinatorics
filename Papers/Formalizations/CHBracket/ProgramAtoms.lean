import Formalizations.CHBracket.ProgramInputs

/-!
# Atomic tests on parameterized assignments

The certificate interprets the same two fixed formulas for all
internal programs, regardless of the sizes of their variable indices.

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

namespace Programs
open YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport (pairing)
variable {S : Structure.{1}} {κ U D V J w A B R F E H T P L K I₀ G Q Z₀ N a b c d e g h i j k m n p q r s t x y z : S.Domain}

namespace Tests
variable {C : Certificate S}

theorem atomic {L : Type 1} (x u v : L → C.T) (a b : C.T) (hu : C.Maps x u) (hv : C.Maps x v) :
    C.TestSet x (fun i => ReadsMem_d (S := C.M) a (u i) b (v i)) ∧
    C.TestSet x (fun i => ReadsEq_d (S := C.M) a (u i) b (v i)) := by
  let ρ : L → Env C.M 4 := fun i => ⟨![a,u i,b,v i],fun _ => a⟩
  have h : C.Coded x ρ := by
    refine ⟨fun j => ?_,fun _ => Certificate.const x a⟩
    fin_cases j
    · exact Certificate.const x a
    · exact hu
    · exact Certificate.const x b
    exact hv
  exact ⟨(C.represents (readsMem_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)) h).congr
    (fun i => readsMem_sat_l C.ext (ρ i) _ _ _ _),
    (C.represents (readsEq_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)) h).congr
    (fun i => readsEq_sat_l C.ext (ρ i) _ _ _ _)⟩

theorem atoms (Z : S.Models ZFC) (space : S.IsFunctionSpace (pairing Z) E w C.U)
    (input : Input_d (S := S) C.U C.F E w T) (hi : S.mem i w) (hj : S.mem j w) :
    C.TestSet (IndexOf.x (C := C) (E := E) (T := T)) (fun l =>
      ∃ x y, Rd_entry_d i x l.f ∧ Rd_entry_d j y l.f ∧ S.mem x y) ∧
    C.TestSet (IndexOf.x (C := C) (E := E) (T := T)) (fun l =>
      ∃ x, Rd_entry_d i x l.f ∧ Rd_entry_d j x l.f) := by
  obtain ⟨a,u,hu,p⟩ := coordinate input hi
  obtain ⟨b,v,hv,q⟩ := coordinate input hj
  obtain ⟨m,e⟩ := atomic _ _ _ a b hu hv
  refine ⟨m.congr (fun l => ?_),e.congr (fun l => ?_)⟩
  · constructor
    · rintro ⟨x,y,t,r,h⟩
      exact ⟨x.val,y.val,(p _ _).mp t,(q _ _).mp r,h⟩
    rintro ⟨x,y,t,r,h⟩
    have fn := (space _).mp l.valid
    let X : C.T := ⟨x,fn.output_mem_of_pairMember t⟩
    let Y : C.T := ⟨y,fn.output_mem_of_pairMember r⟩
    exact ⟨X,Y,(p _ _).mpr t,(q _ _).mpr r,h⟩
  constructor
  · rintro ⟨x,t,r⟩
    exact ⟨x.val,(p _ _).mp t,(q _ _).mp r⟩
  rintro ⟨x,t,r⟩
  let X : C.T := ⟨x,((space _).mp l.valid).output_mem_of_pairMember t⟩
  exact ⟨X,(p _ _).mpr t,(q _ _).mpr r⟩

end Tests

end Programs
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
