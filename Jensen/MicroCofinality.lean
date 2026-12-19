import MicroModel

/-! # Every constructible set occurs in the hierarchy

Relativization and the transfer of the Jensen recursion certificate
adapt YesMetaZFC, InnerModel/Jensen/Constructibility, at
cce4b9748698ad67a1250d1e823a7f2bcf89574d (Apache-2.0).
The union class satisfies KP with membership induction and contains
every ordinal. Its own Jensen recursion at a is a certificate for
the ambient recursion at the same a. Uniqueness puts the actual
ambient Jensen level into the class. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m p q a b x y z w i k e f β d c u l α A C L N E F P Q h o G H J K O S γ δ η ξ  : M.Domain}
open YesMetaZFC.SetTheory.Internal

noncomputable def unionRel : {n : Nat} → Formula 1 n → Formula 1 n
  | _, .falsum => .falsum
  | _, .truth => .truth
  | _, .mem s t => .mem s t
  | _, .atom r hr ts => .atom r hr ts
  | _, .neg φ => .neg (unionRel φ)
  | _, .conj φ ψ => .conj (unionRel φ) (unionRel ψ)
  | _, .disj φ ψ => .disj (unionRel φ) (unionRel ψ)
  | _, .imp φ ψ => .imp (unionRel φ) (unionRel ψ)
  | _, .iff φ ψ => .iff (unionRel φ) (unionRel ψ)
  | _, .forallE φ => .forallE (.imp (inside_m .newest) (unionRel φ))
  | _, .existsE φ => .existsE (.conj (inside_m .newest) (unionRel φ))

@[simp] theoremₛ unionRel_closed {n} (φ : Formula 1 n) (hφ : φ.FreeClosed) : (unionRel φ).FreeClosed := by
  induction φ <;> simp_all -implicitDefEqProofs [unionRel, Definitional.Formula.FreeClosed]

theoremₛ unionRel_sat (Z : M.Models ZF) .. (φ) (ρ : Env (unionModel Z) n) :
    Formula.satisfies ρ φ ↔
      Formula.satisfies (image_env_l (M := unionModel Z) (N := M) Subtype.val ρ) (unionRel φ) := by
  induction φ with
  | falsum => simp only [unionRel, Formula.satisfies_falsum_iff]
  | truth => simp only [unionRel, Formula.satisfies_truth_iff]
  | mem s t => exact unionDelta Z (.mem s t) ρ
  | atom r hr ts => exact unionDelta Z (.atom r hr ts) ρ
  | neg φ ih => simpa only [unionRel, Formula.satisfies_neg_iff] using not_congr (ih ρ)
  | conj φ ψ ih jh => simpa only [unionRel, Formula.satisfies_conj_iff] using and_congr (ih ρ) (jh ρ)
  | disj φ ψ ih jh => simpa only [unionRel, Formula.satisfies_disj_iff] using or_congr (ih ρ) (jh ρ)
  | imp φ ψ ih jh => simpa only [unionRel, Formula.satisfies_imp_iff] using imp_congr (ih ρ) (jh ρ)
  | iff φ ψ ih jh => simpa only [unionRel, Formula.satisfies_iff_iff] using iff_congr (ih ρ) (jh ρ)
  | forallE φ ih =>
    simp only [unionRel, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      inside_sat_l (pairs Z) Z.1, Definitional.Term.eval_newest]
    have tr (x : (unionModel Z).Domain) : Formula.satisfies (ρ.push x) φ ↔
        Formula.satisfies ((image_env_l (M := unionModel Z) (N := M) Subtype.val ρ).push x.val) (unionRel φ) := by
      have h := ih (ρ.push x)
      rw [image_env_push_l (M := unionModel Z) (N := M) Subtype.val ρ x] at h
      exact h
    exact ⟨fun h x hx => (tr ⟨x, hx⟩).mp (h ⟨x, hx⟩), fun h x => (tr x).mpr (h x.val x.property)⟩
  | existsE φ ih =>
    simp only [unionRel, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      inside_sat_l (pairs Z) Z.1, Definitional.Term.eval_newest]
    have tr (x : (unionModel Z).Domain) : Formula.satisfies (ρ.push x) φ ↔
        Formula.satisfies ((image_env_l (M := unionModel Z) (N := M) Subtype.val ρ).push x.val) (unionRel φ) := by
      have h := ih (ρ.push x)
      rw [image_env_push_l (M := unionModel Z) (N := M) Subtype.val ρ x] at h
      exact h
    exact ⟨fun ⟨x, hx⟩ => ⟨x.val, x.property, (tr x).mp hx⟩,
      fun ⟨x, hx, hp⟩ => ⟨⟨x, hx⟩, (tr ⟨x, hx⟩).mpr hp⟩⟩

theoremₛ unionKPi (Z : M.Models ZF) : (unionModel Z).Models KPi := by
  refine KPi.models_iff_l.mpr ⟨unionKP Z, ?_⟩
  intro n φ ρ step x
  let η := image_env_l (M := unionModel Z) (N := M) Subtype.val ρ
  let ψ : UnarySchema n := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed, φ.code.closed]] .imp (inside_m .newest) (unionRel φ.code.erase) }
  have hψ a : ψ.denote η a ↔ (Inside_d (pairs Z) a → Formula.satisfies (η.push a) (unionRel φ.code.erase)) := by
    simp only [schema_eval, ψ, Formula.satisfies_imp_iff,
      inside_sat_l (pairs Z) Z.1, Definitional.Term.eval_newest]
  have tr (z : (unionModel Z).Domain) : φ.denote ρ z ↔ Formula.satisfies (η.push z.val) (unionRel φ.code.erase) := by
    have h := unionRel_sat Z φ.code.erase (ρ.push z)
    rw [image_env_push_l (M := unionModel Z) (N := M) Subtype.val ρ z] at h
    exact (UnarySchema.denote_iff φ ρ z).trans h
  apply (tr x).mpr
  apply (hψ x.val).mp ((KPi.models_iff_l.mp (ZF.models_kpi_l Z)).2 ψ η ?_ x.val) x.property
  intro a ih
  apply (hψ a).mpr
  intro ha
  let z : (unionModel Z).Domain := ⟨a, ha⟩
  exact (tr z).mp (step z (fun y hy => (tr y).mpr ((hψ y.val).mp (ih y.val hy) y.property)))

theoremₛ unionSigma (Z : M.Models ZF) {n} (φ : S1_binary n) (ρ : Env (unionModel Z) n)
    {x y} (h : φ.schema.denote ρ x y) :
    φ.schema.denote (image_env_l (M := unionModel Z) (N := M) Subtype.val ρ) x.val y.val := by
  obtain_dep ⟨w, hw⟩ := (φ.sat_l ρ x y).mp h
  have h := (unionDelta Z φ.matrix.delta0 (((ρ.push x).push y).push w)).mp
    ((UnarySchema.denote_iff φ.matrix.toUnarySchema ((ρ.push x).push y) w).mp hw)
  rw [image_env_push_l (M := unionModel Z) (N := M) Subtype.val ((ρ.push x).push y) w,
    image_env_push_l (M := unionModel Z) (N := M) Subtype.val (ρ.push x) y,
    image_env_push_l (M := unionModel Z) (N := M) Subtype.val ρ x] at h
  exact (φ.sat_l _ x.val y.val).mpr ⟨w.val,
    (UnarySchema.denote_iff φ.matrix.toUnarySchema _ w.val).mpr h⟩

theoremₛ unionUp (Z) {a Y}
    (hy : Jh_value_d (M := unionModel Z) a Y) : Jh_value_d (M := M) a.val Y.val := by
  have h := unionSigma Z (rc_value_s jh_op_s) (jh_env_l a) hy
  exact (Iff.of_eq (congrArg (Definitional.ClosedFormula.denote (M := M) (rc_value_s jh_op_s).schema.code)
    (funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))).mp h

theorem in_union_layer (Z : M.Models ZF) (a : (unionModel Z).Domain) (Y : M.Domain)
    (h : Jh_value_d (M := M) a.val Y) : Inside_d (pairs Z) Y :=
  (jh_value_exists_l (unionKPi Z) a).elim fun W r =>
    Eq.mpr (congrArg (Inside_d (pairs Z))
      (jh_value_unique_l (ZF.models_kpi_l Z) h (unionUp Z r))) W.property

theorem in_union_j (Z : M.Models ZF) (a Y : M.Domain) (h : J_d a Y) :
    Inside_d (pairs Z) Y :=
  in_union_layer Z ⟨a,inside_ordinal Z h.1⟩ Y h.2

theorem constructible_inside (Z : M.Models ZF) (h : L_d x) : Inside_d (pairs Z) x :=
  h.elim fun a g => g.elim fun Y p => (in_union_j Z a Y p.1).transitive p.2

/-- No external well-foundedness, transitivity or standard ω assumption. -/
theoremₛ layers_cofinal (Z : M.Models ZF) (hw : M.IsOmega ω) (all : ∀ x : M.Domain, L_d x)
    (K : M.Domain) : ∃ γ U L, Layer_d (pairs Z) ω γ U L ∧ M.mem K U :=
  (constructible_inside Z (all K)).atLevel hw

end InfinitaryCombinatorics.Jensen.Fine
