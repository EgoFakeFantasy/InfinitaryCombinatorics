import EDForcing

/-! Three parts of the object theorem: construct the ground data, realize the factor against a new bank, force a simultaneous ED real. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Eventual
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Law_d / law_m () in M using I₀ :=
  ⟪(∀ w μ θ γ α δ, Formula.satisfies_isOmega_iff(w) → Target_d(w,μ) →
    Formula.satisfies_isInfiniteCardinal_iff(w,θ) →
    Formula.satisfies_cardinalLessOrEqual_iff(θ,μ) → γ ∈ μ →
    Capacity_d(w,μ) → hartogs_sat_l(α,μ) →
    Formula.satisfies_cardinalLessOrEqual_iff(δ,α) →
    ∃ P o Y A H W, Prepared_d(w,γ,μ,θ,δ,P,o,Y,A,H,W)) ∧
   (∀ w γ μ θ P o Y A H W F S, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isOrdinal_iff(μ) → γ ⊆ μ → Kit_d(w,γ,μ,θ,P,o,Y,A,H,W) →
    Available_d(w,H,F) → BaireRows_d(w,γ,S) →
    ∃ Q, preord_sat_l(P,Q) ∧ top_sat_l(P,Q,o) ∧ ccc_sat_l(w,P,Q,P) ∧
      Handles_d(w,P,Q,Y,A,H,W,F) ∧ Realizes_d(w,μ,P,S,Q)) ∧
    ∀ w μ θ P Y S Q o a t, Formula.satisfies_isOmega_iff(w) →
      w ∈ μ → Stock_d(w,μ,θ,P,Y) → Realizes_d(w,μ,P,S,Q) →
      top_sat_l(P,Q,o) → check_sat_l(o,w,a) → check_sat_l(o,S,t) →
      force_all_anchor_sat_l[⟨different_m (.bound 1) .newest,
        different_m_freeClosed _ _ rfl rfl⟩] (rowₛ[t,a],P,Q,P)⟫

noncomputable def law : Sentence := ⟨law_m,law_m_freeClosed⟩

theoremₛ derives_law : Derives ZFC law := by
  apply Values.derive_on_countable_grounds
  intro N C enum surj η
  apply (law_sat_l (pairing C) C.1 η).mpr
  refine ⟨fun _ _ _ _ _ _ => prepare C,fun _ _ _ _ _ _ _ _ _ _ _ _ => realize C,?_⟩
  intro w μ θ P Y S Q o a t hw lt ps real top' ca ct p hp ne
  have z := ZFC.models_zf_l C
  have name {v r} (c : Check_d N o v r) := check_name_l N (check_range_l N z) top'.1 c
  let ρ : Env N 2 := ⟨Surface.sp_cons t (Surface.sp_cons a Fin.elim0), fun _ => P⟩
  obtain_dep ⟨cent,D,rows,sub,ed⟩ := real
  have O := ordered C ed
  apply forces_countable_l O z enum surj (different_m (.bound 1) .newest)
    (different_m_freeClosed _ _ rfl rfl) ρ
    (Fin.cases (name ct) (Fin.cases (name ca) (fun i => Fin.elim0 i))) hp ne
  intro U gen gp ξ val
  have gb := gen.upward p o gp top'.1 (top'.2 p hp)
  have ez := preserves_zfc_l O C gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O z gen gb
  apply (different_sat_l (pairing ez) ez.1 ξ (.bound 1) .newest).mpr
  change Different_d _ (ξ.bound 1) (ξ.bound 0)
  have ea : ξ.bound 1 = e w := qval_unique_l (val 1) (chk w a ca)
  have et : ξ.bound 0 = e S := qval_unique_l (val 0) (chk S t ct)
  rw [ea,et]
  exact adds C hw lt ps ⟨cent,D,rows,sub,ed⟩ gen gb e chk inj full ez

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
