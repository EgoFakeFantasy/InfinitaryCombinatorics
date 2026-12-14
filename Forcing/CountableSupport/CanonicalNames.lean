import NamedStep

/-! Canonical names for a parameter-free definition of an ordered triple.
The order is quantified first, then the carrier, then the top element.
Projecting away the remaining variables lets the unique maximum principle
supply the three actual names successively. -/

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Definable

variable (φ : UnarySchema 2)

/-- Projection to the relation and carrier, and then to the relation alone. -/
noncomputable def carrier : UnarySchema 1 := ⟨.existsE φ.code⟩
noncomputable def relation : UnarySchema 0 := ⟨.existsE (carrier φ).code⟩

/-- Only ordinary satisfaction in ZFC is required. Uniqueness is literal
uniqueness of the codes in each model, including the top element. -/
structure Defines : Prop where
  total : ∀ (N : Structure.{u}), N.Models ZFC → ∀ η : Env N 0,
    ∃ T, (relation φ).denote η T
  order_unique : ∀ (N : Structure.{u}), N.Models ZFC → ∀ (η : Env N 0) T S,
    (relation φ).denote η T → (relation φ).denote η S → T = S
  carrier_unique : ∀ (N : Structure.{u}), N.Models ZFC → ∀ (η : Env N 1) A B,
    (carrier φ).denote η A → (carrier φ).denote η B → A = B
  top_unique : ∀ (N : Structure.{u}), N.Models ZFC → ∀ (η : Env N 2) a b,
    φ.denote η a → φ.denote η b → a = b

noncomputable def nilEnv (x : M.Domain) : Env M 0 := ⟨Fin.elim0, fun _ => x⟩

/- An internal predicate, using the upstream normalizer. All predicates
are forced globally, so that the names are independent of any generic. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate Codes_d / codes_m (B R A T t) in M using I :=
  ⟪name_sat_l(B, T) ∧ name_sat_l(B, A) ∧ name_sat_l(B, t) ∧
    norm_name_sat_l(B, R, B, T, T) ∧ norm_name_sat_l(B, R, B, A, A) ∧
    norm_name_sat_l(B, R, B, t, t) ∧
    force_all_anchor_sat_l[⟨(relation φ).code.erase, (relation φ).code.closed⟩] (rowₛ[T], B, R, B) ∧
    force_all_anchor_sat_l[⟨(carrier φ).code.erase, (carrier φ).code.closed⟩] (rowₛ[A,T], B, R, B) ∧
    force_all_anchor_sat_l[⟨φ.code.erase, φ.code.closed⟩] (rowₛ[t,A,T], B, R, B)⟫

noncomputable def nameSchema : BinarySchema 4 := {
  code := closedₛ[by exact codes_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl]
    codes_m φ (.bound 5) (.bound 4) (.bound 2) (.bound 1) .newest }

theorem decode (ρ : Env M 0) (B R b A T t) :
    names (nameSchema φ) ρ B R b A T t ↔
      Name_d M B T ∧ Name_d M B A ∧ Name_d M B t ∧
      Norm_name_d M pairs B R B T T ∧ Norm_name_d M pairs B R B A A ∧
      Norm_name_d M pairs B R B t t ∧
      (∀ p, M.mem p B → p ≠ B → Forces_d M B R B (relation φ).code.erase ((nilEnv B).push T) p) ∧
      (∀ p, M.mem p B → p ≠ B → Forces_d M B R B (carrier φ).code.erase (((nilEnv B).push T).push A) p) ∧
      ∀ p, M.mem p B → p ≠ B → Forces_d M B R B φ.code.erase ((((nilEnv B).push T).push A).push t) p := by
  have one : (⟨Surface.sp_cons T Fin.elim0, fun _ => B⟩ : Env M 1) = (nilEnv B).push T := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (fun i => Fin.elim0 i)), rfl⟩
  have two : (⟨Surface.sp_cons A (Surface.sp_cons T Fin.elim0), fun _ => B⟩ : Env M 2) =
      ((nilEnv B).push T).push A := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))), rfl⟩
  have three : (⟨Surface.sp_cons t (Surface.sp_cons A (Surface.sp_cons T Fin.elim0)), fun _ => B⟩ :
      Env M 3) = (((nilEnv B).push T).push A).push t := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))), rfl⟩
  rw [← two] at three
  rw [← one] at two
  simp only [names, nameSchema, schema_eval, codes_sat_l φ pairs Z.1, Codes_d]
  rw [← one, ← two, ← three]
  rfl

include Z in
/-- No assumption about names in a forcing extension occurs in the input. -/
theorem canonical (spec : Defines.{u} φ) (ρ : Env M 0) {B R} (O : Cond_order_d M B R B)
    (b : M.Domain) :
    ∃ A T t, names (nameSchema φ) ρ B R b A T t ∧
      ∀ A' T' t', names (nameSchema φ) ρ B R b A' T' t' → A' = A ∧ T' = T ∧ t' = t := by
  have existsT (N : Structure.{u}) (hN : N.Models ZFC) (η : Env N 0) :
      Formula.satisfies η (.existsE (relation φ).code.erase) :=
    by simpa only [schema_eval, Formula.satisfies_exists_iff] using spec.total N hN η
  have un {m} (θ : UnarySchema m) (uniq : ∀ (N : Structure.{u}), N.Models ZFC →
      ∀ (η : Env N m) s t, θ.denote η s → θ.denote η t → s = t)
      (env : Env M m) (henv : ∀ i, Name_d M B (env.bound i)) (p) (hp : M.mem p B) (nz : p ≠ B) :=
    forces_valid_l O Z (unique_m θ) (unique_closed_l θ)
      (fun N hN η => (unique_sat_l hN.1 θ η).mpr (uniq N hN η)) env henv hp nz
  have empty : ∀ i, Name_d M B ((nilEnv B).bound i) := fun i => Fin.elim0 i
  obtain_dep ⟨T, nt, normT, ft, ut⟩ := unique_maximum_l O zf (relation φ) (nilEnv B) empty
    (fun p hp nz => forces_valid_l O Z _ (by
      simpa only [Definitional.Formula.FreeClosed] using (relation φ).code.closed)
      existsT _ empty hp nz) (un _ spec.order_unique _ empty)
  have enT : ∀ i, Name_d M B (((nilEnv B).push T).bound i) := Fin.cases nt empty
  obtain_dep ⟨A, na, normA, fa, ua⟩ := unique_maximum_l O zf (carrier φ)
    ((nilEnv B).push T) enT ft (un _ spec.carrier_unique _ enT)
  have enA : ∀ i, Name_d M B ((((nilEnv B).push T).push A).bound i) := Fin.cases na enT
  obtain_dep ⟨t, nh, normH, fh, uh⟩ := unique_maximum_l O zf φ
    (((nilEnv B).push T).push A) enA fa (un _ spec.top_unique _ enA)
  refine ⟨A, T, t, (decode Z φ ρ B R b A T t).mpr
    ⟨nt, na, nh, normT, normA, normH, ft, fa, fh⟩, ?_⟩
  intro A' T' t' raw
  obtain_dep ⟨nt', na', nh', a, c, d, ft', fa', fh'⟩ := (decode Z φ ρ B R b A' T' t').mp raw
  have eqT := ut T' nt' a ft'
  subst T'
  have eqA := ua A' na' c fa'
  subst A'
  exact ⟨rfl, rfl, uh t' nh' d fh'⟩

end Definable

end InfinitaryCombinatorics.CountableSupport
