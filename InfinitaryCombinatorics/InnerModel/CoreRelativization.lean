import InfinitaryCombinatorics.InnerModel.CoverSentence
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHullCollapse

/-! # Relativizing sentences to the Dodd–Jensen core

The translation is a fixed operation on syntax before choosing any model.
The guard is the actual definable class, full below each of its elements.
Definition atoms use the project's bounded absoluteness theorem.
This is a schema on external formula codes.

The recursion generalizes YesMetaZFC's l_rel_m in
SetTheory.InnerModel.Jensen.Constructibility (Apache-2.0).
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

universe v

namespace Guarded

abbrev Guard := ∀ {d : Nat}, Term d → Formula 1 d

def translate (g : Guard) : {n : Nat} → Formula 1 n → Formula 1 n
  | _, .falsum => .falsum
  | _, .truth => .truth
  | _, .mem s t => .mem s t
  | _, .atom r hr ts => .atom r hr ts
  | _, .neg φ => .neg (translate g φ)
  | _, .conj φ ψ => .conj (translate g φ) (translate g ψ)
  | _, .disj φ ψ => .disj (translate g φ) (translate g ψ)
  | _, .imp φ ψ => .imp (translate g φ) (translate g ψ)
  | _, .iff φ ψ => .iff (translate g φ) (translate g ψ)
  | _, .forallE φ => .forallE (.imp (g .newest) (translate g φ))
  | _, .existsE φ => .existsE (.conj (g .newest) (translate g φ))

theoremₛ closed (g : Guard) (cg : ∀ d, (g (.newest : Term (d + 1))).FreeClosed)
    {n} (p : Formula 1 n) (cp : p.FreeClosed) : (translate g p).FreeClosed := by
  induction p <;> simp_all -implicitDefEqProofs [translate, Definitional.Formula.FreeClosed]

variable {N : Structure.{v}} (g : Guard) (e : N.Domain → M.Domain) (inj : Function.Injective e)
  (full : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
  (guard : ∀ {d} (ρ : Env M d) (x : M.Domain),
    Formula.satisfies (ρ.push x) (g .newest) ↔ ∃ y, e y = x)
include inj full guard

theoremₛ satisfies_iff {n} (p : Formula 1 n) (ρ : Env N n) :
    Formula.satisfies ρ p ↔ Formula.satisfies (image_env_l e ρ) (translate g p) := by
  induction p with
  | falsum => simp only [translate, Formula.satisfies_falsum_iff]
  | truth => simp only [translate, Formula.satisfies_truth_iff]
  | mem s t => exact delta0_image_l e inj full (.mem s t) ρ
  | atom r h ts => exact delta0_image_l e inj full (.atom r h ts) ρ
  | neg p ih => simpa only [translate, Formula.satisfies_neg_iff] using not_congr (ih ρ)
  | conj p q ih jh => simpa only [translate, Formula.satisfies_conj_iff] using and_congr (ih ρ) (jh ρ)
  | disj p q ih jh => simpa only [translate, Formula.satisfies_disj_iff] using or_congr (ih ρ) (jh ρ)
  | imp p q ih jh => simpa only [translate, Formula.satisfies_imp_iff] using imp_congr (ih ρ) (jh ρ)
  | iff p q ih jh => simpa only [translate, Formula.satisfies_iff_iff] using iff_congr (ih ρ) (jh ρ)
  | forallE p ih =>
    simp only [translate, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, guard]
    constructor
    · rintro h _ ⟨x, rfl⟩
      rw [← image_env_push_l]
      exact (ih _).mp (h x)
    · intro h x
      apply (ih _).mpr
      rw [image_env_push_l]
      exact h _ ⟨x, rfl⟩
  | existsE p ih =>
    simp only [translate, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, guard]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨e x, ⟨x, rfl⟩, ?_⟩
      rw [← image_env_push_l]
      exact (ih _).mp hx
    · rintro ⟨_, ⟨x, rfl⟩, hx⟩
      refine ⟨x, (ih _).mpr ?_⟩
      rw [image_env_push_l]
      exact hx

end Guarded

variable (p : M.Models KP) in
set_predicate CoreGuard / coreGuard_m (x) in M using p :=
  ⟪∃ w, Formula.satisfies_isOmega_iff(w) ∧ Dj_core_d(w,x)⟫

def inK (s : Sentence) : Sentence :=
  ⟨Guarded.translate @coreGuard_m s.formula,
    Guarded.closed @coreGuard_m (fun _ => by simp -implicitDefEqProofs) s.formula s.freeClosed⟩

section
variable (Z : M.Models ZF) {w : M.Domain} (hw : M.IsOmega w)
local_alias "D" => dj_core_model_l Z w
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

theoremₛ guard_iff {d} (ρ : Env M d) (x : M.Domain) :
    Formula.satisfies (ρ.push x) (coreGuard_m .newest) ↔ ∃ y : D.Domain, e y = x := by
  rw [coreGuard_sat_l (ZF.modelsKP Z)]
  constructor
  · rintro ⟨b, hb, core⟩
    obtain rfl := hb.eq_l Z.1 hw
    exact ⟨⟨x, core⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨w, hw, y.property⟩

theoremₛ inK_iff (s : Sentence) :
    M.SatisfiesSentence (inK s) ↔ D.SatisfiesSentence s := by
  let f := fun _ : FreeVarId => Classical.choice D.nonempty
  let ρ : Env D 0 := ⟨Fin.elim0, f⟩
  have im := dj_core_inner_l Z w
  have tr := Guarded.satisfies_iff @coreGuard_m e im.inj im.full (guard_iff Z hw) s.formula ρ
  have move := Formula.closed_env_l (inK s).formula (inK s).freeClosed
    (ρ := (⟨Fin.elim0, e ∘ f⟩ : Env M 0)) (η := image_env_l e ρ)
    (funext fun i => Fin.elim0 i)
  exact (readClosed (inK s) (e ∘ f)).symm.trans (move.trans (tr.symm.trans (readClosed s f)))

end

theoremₛ inK_zf_derives {s} (pr : Derives ZF s) : Derives ZF (inK s) := by
  apply Jensen.of_models .extensionality
  intro N Z
  obtainₛ w, hw := ⟪ωₛ[N]⟫ via Z
  exact (inK_iff Z hw s).mpr (FirstOrderSemantics.sound_l (dj_core_zf_l Z hw) pr)

theoremₛ inK_zfc_derives {s} (pr : Derives ZFC s) : Derives ZFC (inK s) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  let Z := ZFC.models_zf_l C
  obtainₛ w, hw := ⟪ωₛ[N]⟫ via Z
  exact (inK_iff Z hw s).mpr (FirstOrderSemantics.sound_l (dj_core_zfc_l C hw) pr)

end InfinitaryCombinatorics.DoddJensen
