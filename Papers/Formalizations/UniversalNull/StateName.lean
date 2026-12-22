import Formalizations.UniversalNull.Birth
import CanonicalNames

/-! One name for the initial state, chosen before the generic.
The initial families may themselves be names. The assertion forced at
every condition is an implication so that the same name also works on
every restriction forcing compatibility. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate Compatible_d / compatible_m (B S z F G) in M using J :=
  ⟪algebra_sat_l(B,S,z) ∧ base_sat_l(B,S,z,F) ∧ base_sat_l(B,S,z,G) ∧
    ∀ f ∈ F, ∀ g ∈ G, ∀ d, BooleanZF.meet_sat_d(B,S,f,g,d) →
      ¬ Formula.satisfies_extensionalEq_iff_eq(d,z)⟫

set_predicate Answer_d / answer_m (B S z F G t) in M using J :=
  ⟪Compatible_d(B,S,z,F,G) → state_sat_l(B,S,z,t) ∧ F ⊆ t ∧ G ⊆ t⟫
end

def answer : UnarySchema 5 := {
  code := closedₛ answer_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }

theoremₛ read_answer (η : Env M 5) (t : M.Domain) : answer.denote η t ↔
    Answer_d pairs (η.bound 4) (η.bound 3) (η.bound 2) (η.bound 1) (η.bound 0) t := by
  apply (UnarySchema.denote_iff answer η t).trans
  exact answer_sat_l pairs Z.1 (η.push t) (.bound 5) (.bound 4) (.bound 3) (.bound 2)
    (.bound 1) .newest

include Z in
theoremₛ total (η : Env M 5) : Formula.satisfies η (.existsE answer.code.erase) := by
  apply (Formula.satisfies_exists_iff _ _).mpr
  obtain_dep ⟨w,hw⟩ := ZF.exists_omega zf
  by_cases h : Compatible_d pairs (η.bound 4) (η.bound 3) (η.bound 2) (η.bound 1) (η.bound 0)
  · obtain_dep ⟨t,ok⟩ := joint_in_model Z w _ _ _ _ _ hw h.1 h.2.1 h.2.2.1 h.2.2.2
    exact ⟨t,(UnarySchema.denote_iff answer η t).mp ((read_answer Z η t).mpr (fun _ => ok))⟩
  exact ⟨w,(UnarySchema.denote_iff answer η w).mp ((read_answer Z η w).mpr
    (fun good => (h good).elim))⟩

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate Names_d / names_m () bound in M using J :=
  ⟪∀ D V B S z F G, cond_order_sat_l(D,V,D) →
    name_sat_l(D,B) → name_sat_l(D,S) → name_sat_l(D,z) → name_sat_l(D,F) → name_sat_l(D,G) →
    ∃ t, name_sat_l(D,t) ∧ norm_name_sat_l(D,V,D,t,t) ∧
      force_all_anchor_sat_l[⟨answer.code.erase,answer.code.closed⟩] (rowₛ[t,G,F,z,S,B],D,V,D)⟫
end

theoremₛ names_in_model : Names_d pairs := by
  intro D V B S z F G order nb ns nz nf ng
  let ρ : Env M 5 := ⟨Surface.sp_cons G (Surface.sp_cons F (Surface.sp_cons z
    (Surface.sp_cons S (Surface.sp_cons B Fin.elim0)))), fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) :=
    Fin.cases ng (Fin.cases nf (Fin.cases nz (Fin.cases ns (Fin.cases nb (fun i => Fin.elim0 i)))))
  obtain_dep ⟨t,nt,norm,pick⟩ := maximum_l order Z answer ρ names
  refine ⟨t,nt,norm,?_⟩
  intro p hp ne
  have env : (⟨Surface.sp_cons t ρ.bound,fun _ => D⟩ : Env M 6) = ρ.push t := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
  rw [env]
  apply (pick p hp ne).mp
  exact forces_valid_l order Z (.existsE answer.code.erase) answer.code.closed
    (fun _ zfc => total zfc) ρ names hp ne

def names : Sentence := ⟨names_m,names_m_freeClosed⟩

theoremₛ derives_names : Derives ZFC names := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (names_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (names_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
