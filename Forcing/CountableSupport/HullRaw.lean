import HullWitness

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable (hE : Extensional M) {n : Nat} (φ : Formula 1 (n+8)) in
set_predicate ForcedBit_d / forcedBit_m (ρ:assign[n] w a c d v h t B R b y s) in M using hE :=
  ⟪∃ z, check_sat_l(b, y, z) ∧ force_at_sat_l[φ]
        (consₛ(z, consₛ(t, consₛ(h, consₛ(v, consₛ(d, consₛ(c, consₛ(a, consₛ(w, ρ)))))))), B, R, B, s)⟫

variable (hE : Extensional M) {n : Nat} (φ : Formula 1 (n+8)) in
set_predicate Raw_d / raw_m (ρ:assign[n] ω A B R b D V H W J) in M using hE, φ :=
  ⟪∃ w a c d v h t, check_sat_l(b, ω, w) ∧ check_sat_l(b, A, a) ∧
    check_sat_l(b, B, c) ∧ check_sat_l(b, D, d) ∧ check_sat_l(b, V, v) ∧
    check_sat_l(b, H, h) ∧ gname_sat_l(B, b, t) ∧
    ∀ y s, entry_sat_l(y, s, J) ↔ y ∈ W ∧ s ∈ B ∧
      ForcedBit_d(ρ, w, a, c, d, v, h, t, B, R, b, y, s)⟫

theorem raw_spec (hE : Extensional M) (ρ : Env M 0) (ω A B R b D V H W J : M.Domain) :
    Raw_d (n := 0) continueFormula ρ ω A B R b D V H W J ↔
    ∃ w a c d v h t, Check_d M b ω w ∧ Check_d M b A a ∧ Check_d M b B c ∧
      Check_d M b D d ∧ Check_d M b V v ∧ Check_d M b H h ∧ Gname_d (M := M) B b t ∧
      ∀ y s, Entry_d M y s J ↔ M.mem y W ∧ M.mem s B ∧
        ∃ z, Check_d M b y z ∧ Forces_d M B R B continueFormula (denialEnv w a c d v h t z) s := by
  unfold Raw_d ForcedBit_d
  iterate 7 (apply exists_congr; intro)
  iterate 7 apply and_congr Iff.rfl
  iterate 2 (apply forall_congr'; intro)
  apply iff_congr Iff.rfl
  iterate 2 apply and_congr Iff.rfl
  apply exists_congr
  intro z
  apply and_congr Iff.rfl
  exact forces_env_l hE continueFormula continue_closed _ _
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))))))) _

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
