import HullChoice

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

/- The second input is a ground parameter. The other argument of
the formula is the canonical generic. One name works at every
generic in which a witness exists. -/
variable (hE : Extensional M) {n : Nat} (φ : UnarySchema (n+2)) in
set_predicate MaxName_d / maxName_m (ρ:assign[n] b x t) in M using hE, φ :=
  ⟪∀ l a B R, kpair_sat_l(x, l, a) → kpair_sat_l(l, B, R) →
    b ∈ B → cond_order_sat_l(B, R, B) →
    ∃ w g, check_sat_l(b, a, w) ∧ gname_sat_l(B, b, g) ∧ name_sat_l(B, t) ∧
    ∀ p ∈ B, force_at_sat_l[Definitional.Formula.existsE φ.code.erase]
      (consₛ(g, consₛ(w, ρ)), B, R, B, p) →
      force_at_sat_l[φ.code.erase] (consₛ(t, consₛ(g, consₛ(w, ρ))), B, R, B, p)⟫

variable (φ : UnarySchema 2)

theorem max_spec (hE : Extensional M) (ρ : Env M 0) (b x t : M.Domain) :
    MaxName_d (n := 0) φ ρ b x t ↔
    ∀ l a B R, KPair_d M x l a → KPair_d M l B R → M.mem b B → Cond_order_d M B R B →
      ∃ w g, Check_d M b a w ∧ Gname_d (M := M) B b g ∧ Name_d M B t ∧
        ∀ p, M.mem p B →
          Forces_d M B R B (.existsE φ.code.erase) (((Definable.nilEnv b).push w).push g) p →
          Forces_d M B R B φ.code.erase ((((Definable.nilEnv b).push w).push g).push t) p := by
  unfold MaxName_d
  iterate 4 (apply forall_congr'; intro)
  iterate 4 (apply imp_congr_right; intro)
  iterate 2 (apply exists_congr; intro)
  iterate 3 apply and_congr Iff.rfl
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro _
  exact imp_congr (forces_env_l hE (.existsE φ.code.erase) φ.code.closed _ _
      (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) p)
    (forces_env_l hE _ φ.code.closed _ _
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))) p)

include Z in
theorem get_name (b x : M.Domain) : ∃ t, MaxName_d (M := M) (n := 0) φ (Definable.nilEnv b) b x t := by
  simp only [max_spec φ Z.1]
  by_cases valid : ∃ l a B R, KPair_d M x l a ∧ KPair_d M l B R ∧
      M.mem b B ∧ Cond_order_d M B R B
  case neg =>
    exact ⟨b, fun l a B R h j hb o => (valid ⟨l, a, B, R, h, j, hb, o⟩).elim⟩
  obtain_dep ⟨l, a, B, R, h, j, hb, O⟩ := valid
  obtain_dep ⟨w, cw, nw, _⟩ := zf_check_l M zf hb a
  obtain_dep ⟨g, ng⟩ := gname_exists_l zf hb
  let η := ((Definable.nilEnv b).push w).push g
  obtain_dep ⟨t, nt, _, maxT⟩ := maximum_l O Z φ η
    (Fin.cases ng.1 (Fin.cases nw (fun i => Fin.elim0 i)))
  refine ⟨t, fun l' a' B' R' h' j' _ _ => ?_⟩
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M h h'
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M j j'
  exact ⟨w, g, cw, ng, nt, fun p hp =>
    (maxT p hp (fun eq => KP.mem_irrefl_d kp B (eq ▸ hp))).mp⟩

theorem name_selector (b P : M.Domain) :
    ∃ F, Selects pairs P F (MaxName_d (M := M) (n := 0) φ (Definable.nilEnv b) b) := by
  let ρ := (Definable.nilEnv b).push b
  let ψ : BinarySchema 1 := {
    code := closedₛ maxName_m (n := 0) φ Fin.elim0 (.bound 2) (.bound 1) .newest }
  apply select_class Z ψ ρ _ _ P (fun x _ => get_name Z φ b x)
  intro x t
  simp only [schema_eval, ψ]
  refine (maxName_sat_l Z.1 (n := 0) φ ((ρ.push x).push t) Fin.elim0
    (.bound 2) (.bound 1) .newest).trans ?_
  simp only [max_spec φ Z.1]
  exact Iff.rfl

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
