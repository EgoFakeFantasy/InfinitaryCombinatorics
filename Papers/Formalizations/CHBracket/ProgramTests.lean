import Formalizations.CHBracket.ProgramUpdate

/-!
# Separation tests for all internal formula codes

Induction on rows of an internal program takes place in the ambient
model. The quantifier step uses the certificate's projection rule.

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

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Covers_d / programCovers_m (U R E w F n A D r) in S using I :=
  ⟪∀ T, Input_d(U,A,E,w,T) → ∃ P ∈ D,
    ∀ x ∈ U, ∀ f ∈ E, rd_entry0_sat_l(x,f,T) → (x ∈ P ↔ ssat_sat_l(U,R,E,F,n,r,f))⟫

namespace Tests
variable {C : Certificate S}
variable (Z : S.Models ZFC)
local notation "I" => pairing Z
local notation "sat" => Ssat_d I C.U R E F n

theorem from_test (h : ∀ T, Input_d (S := S) C.U C.F E w T → Test C E T (sat r)) :
    Covers_d I C.U R E w F n C.F C.D r := by
  intro T t
  obtain ⟨P,m,e⟩ := h _ t
  exact ⟨P,m,fun x hx f hf l => e ⟨⟨x,hx⟩,f,hf,l⟩⟩

theorem to_test (h : Covers_d I C.U R E w F n C.F C.D r)
    (t : Input_d (S := S) C.U C.F E w T) : Test C E T (sat r) := by
  obtain ⟨P,m,e⟩ := h _ t
  exact ⟨P,m,fun l => e _ l.x.property _ l.valid l.row⟩

theorem step (kp : C.M.Models KP) (model : Smem_d I d C.U R)
    (space : S.IsFunctionSpace I E w C.U) (code : Sfm_d I w n F)
    (eval : Seval_d I C.U R E F n H) (hr : S.mem r n)
    (ih : ∀ i, S.mem i r → Covers_d I C.U R E w F n C.F C.D i) :
    Covers_d I C.U R E w F n C.F C.D r := by
  have z := ZFC.models_zf_l Z
  obtain ⟨c,h⟩ := (code.2.1.2.2 _).mp hr
  apply from_test
  intro T t
  rcases code.2.2 _ _ h with ⟨i,j,o,a,b⟩|⟨i,j,o,a,b⟩|⟨i,j,o,a,b⟩|⟨i,j,o,a,b⟩
  · apply ((atoms Z space t a b).1).congr
    intro l
    constructor
    · rintro ⟨x,y,u,v,s⟩
      have fn := (space _).mp l.valid
      exact (ssat_rel_l I z code eval h o space l.valid u v).mpr
        ((model.2 x y).mpr ⟨fn.output_mem_of_pairMember u,fn.output_mem_of_pairMember v,s⟩)
    intro g
    obtain ⟨x,_,u⟩ := ((space _).mp l.valid).2.2 i a
    obtain ⟨y,_,v⟩ := ((space _).mp l.valid).2.2 j b
    exact ⟨x,y,u,v,((model.2 _ _).mp ((ssat_rel_l I z code eval h o space l.valid u v).mp g)).2.2⟩
  · apply ((atoms Z space t a b).2).congr
    intro l
    constructor
    · rintro ⟨x,u,v⟩
      exact (ssat_eq_l I z code eval h o space l.valid u v).mpr rfl
    intro g
    obtain ⟨x,_,u⟩ := ((space _).mp l.valid).2.2 i a
    obtain ⟨y,_,v⟩ := ((space _).mp l.valid).2.2 j b
    obtain rfl := (ssat_eq_l I z code eval h o space l.valid u v).mp g
    exact ⟨x,u,v⟩
  · have u := to_test Z (ih i a) t
    have v := to_test Z (ih j b) t
    exact (Certificate.TestSet.either u v).neg.congr fun l =>
      (ssat_nor_l I z code eval h o l.valid).symm
  obtain ⟨P,up⟩ := update Z C.U E T i
  obtain ⟨L,m,e⟩ := update_test Z space up a (to_test Z (ih j b) (update_input Z kp t up))
  obtain ⟨Y,u,l⟩ := C.ops.2.2 _ m
  refine ⟨Y,u,fun v => (l _ v.x.property).trans ?_⟩
  dsimp only
  rw [ssat_exists_l I z code eval h o v.valid]
  constructor
  · rintro ⟨y,hy,xy⟩
    obtain ⟨g,r,s⟩ := (e _ v.x.property _ v.valid v.row _ hy).mp xy
    exact ⟨y,g,hy,r,s⟩
  rintro ⟨y,g,hy,r,s⟩
  exact ⟨y,hy,(e _ v.x.property _ v.valid v.row _ hy).mpr ⟨g,r,s⟩⟩

theorem all_rows (kp : C.M.Models KP) (model : Smem_d I d C.U R)
    (space : S.IsFunctionSpace I E w C.U) (code : Sfm_d I w n F) (hr : S.mem r n) :
    Covers_d I C.U R E w F n C.F C.D r := by
  have z := ZFC.models_zf_l Z
  obtain ⟨H,ev⟩ := seval_exists_l I z C.U R E F code.2.1.1
  let U := C.U
  let A := C.F
  let D := C.D
  let ρ := ((((((((⟨Fin.elim0,fun _ => U⟩ : Env S 0).push U).push R).push E).push w).push F).push n).push A).push D
  let φ : UnarySchema 8 := {
    code := closedₛ programCovers_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read s : φ.denote ρ s ↔ Covers_d I U R E w F n A D s :=
    readₛ programCovers_sat_l I Z.1 (ρ.push s) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  refine (read r).mp (sfm_induction_l I z code φ ρ ?_ hr)
  intro s t ih
  exact (read s).mpr (step Z kp model space code ev t fun j l => (read j).mp (ih _ l))

end Tests

end Programs
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
