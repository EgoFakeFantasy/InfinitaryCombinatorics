import RequestGraph
import RequestDensity

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable {ω A b δ F T γ D V E p : M.Domain}

/-- The fusion can be tested against a counterexample forced by p.
It suffices for just one of the requests to require an extension of p. -/
theorem generic_requests {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (hw : M.IsOmega ω) (rule : Row_rule_d pairs true ω φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (lim : M.IsLimitOrdinal γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hp : M.mem p D) {i} (hi : M.mem i ω)
    (below : ∀ W r, Entry_d M i W E → M.mem r W → Entry_d M r p V)
    (serial : Serial Z ω b F T γ D V E) :
    ∃ U, Generic_d M D V D U ∧ U p ∧ ∀ k, M.mem k ω →
      ∃ W r, Entry_d M k W E ∧ U r ∧ M.mem r W := by
  obtain_dep ⟨A, N, cof, m, η, θ, good, law, state, ⟨x, init⟩, step⟩ := serial
  obtain_dep ⟨q, hq, _, hits⟩ := fuse_serial Z hw rule it lim hd hv cof η θ good law state init step
  obtain_dep ⟨G, g, gq⟩ := internal_generic_l (it.1.stages γ D V hd hv).order enum onto hq
    (fun h => KP.mem_irrefl_d kp D (h ▸ hq))
  obtain_dep ⟨W, t, iw, gt, tw⟩ := hits G g gq i hi
  exact ⟨G, g, g.upward t p gt hp (below W t iw tw), hits G g gq⟩

variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- Transfer a counterexample involving a new set and two checked
parameters to every generic through a single ground condition. -/
theorem force_obstruction (φ : Formula 1 3) (closed : φ.FreeClosed)
    (bad : ∀ E : Structure.{u}, E.Domain → E.Domain → E.Domain → Prop)
    (law : ∀ (E : Structure.{u}), Extensional E → ∀ η : Env E 3,
      Formula.satisfies η φ ↔ bad E (η.bound 2) (η.bound 1) (η.bound 0))
    (row : Row_stage_d M γ D V b) (gen : Generic_d M D V D U)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    {Y} (fail : bad (later) (e ω) (e A) Y) :
    ∃ p t, M.mem p D ∧ Name_d M D t ∧
      ∀ G, Generic_d M D V D G → G p →
        let L := extension_l M zf D V D G
        ∃ (j : M.Domain → L.Domain) (W : L.Domain),
          (∀ a s, Check_d M b a s → Qval_d M D V D G s (j a)) ∧
          (∀ a z, z ∈ j a ↔ ∃ x, M.mem x a ∧ j x = z) ∧ Function.Injective j ∧
          Qval_d M D V D G t W ∧ bad L (j ω) (j A) W := by
  obtain_dep ⟨t, nt, val⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := U) Y
  obtain_dep ⟨w, cw, _⟩ := zf_check_l M zf row.base ω
  obtain_dep ⟨a, ca, _⟩ := zf_check_l M zf row.base A
  let ρ := (((Definable.nilEnv w).push w).push a).push t
  let η := (((Definable.nilEnv Y).push (e ω)).push (e A)).push Y
  obtain_dep ⟨p, gp, forced⟩ := (forcing_closed_truth_l zf row.order gen φ closed ρ η
    (Fin.cases val (Fin.cases (chk A a ca) (Fin.cases (chk ω w cw) (fun i => Fin.elim0 i))))).mpr
      ((law _ (extension_ext_l row.order zf gen) η).mpr fail)
  have hp := (gen.proper p gp).1
  refine ⟨p, t, hp, nt, fun G g h => ?_⟩
  obtain_dep ⟨j, cj, full, inj⟩ := check_map_l row.order zf g (g.upward p b h row.base (row.top p hp))
  obtain_dep ⟨W, tw⟩ := name_value_l (R := V) (z := D) (U := G) nt
  let ξ := (((Definable.nilEnv W).push (j ω)).push (j A)).push W
  exact ⟨j, W, cj, full, inj, tw, (law _ (extension_ext_l row.order zf g) ξ).mp
    ((forcing_closed_truth_l zf row.order g φ closed ρ ξ
      (Fin.cases tw (Fin.cases (cj A a ca) (Fin.cases (cj ω w cw) (fun i => Fin.elim0 i))))).mp
        ⟨p, h, forced⟩)⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
