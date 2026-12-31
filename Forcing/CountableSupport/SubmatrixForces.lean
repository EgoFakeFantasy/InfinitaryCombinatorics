import SubmatrixAbsolute
import MatrixFactorOrder

/-! Equivalence of the two forcing tests for absolute formulas on small names. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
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
variable {n : Nat} {φ : Formula 1 n} {ρ : Env M n}
variable (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (O : order B R B) (big : order D V D) (sub : Complete_d M B R D V)
include enum surj O big sub

include Z in
/-- A statement on a fixed list of smaller names may be tested
in the ambient forcing. Only absoluteness of this formula, not
elementarity of an intermediate extension, is used. -/
theoremₛ forced_iff (fc : φ.FreeClosed) (abs : Absolute.{u} φ)
    (names : ∀ t : Term n, Name_d M B (t.eval ρ)) :
    (∀ p, M.mem p D → Forces_d M D V D φ ρ p) ↔
    (∀ p, M.mem p B → Forces_d M B R B φ ρ p) := by
  constructor
  · intro all p hp
    apply test_suborder Z enum surj O big sub fc names hp
    intro H gen gp η val
    obtain_dep ⟨j,inc⟩ := model Z O big sub gen
    have sat := (forcing_closed_truth_l zf big gen φ fc ρ (image_env_l j η)
      (fun i => inc.names _ _ (val i))).mp ⟨p,gp,all p (sub.1 p hp)⟩
    exact (abs inc.zfc (preserves_zfc_l big Z gen) j inc.injective inc.full η).mpr sat
  intro all p hp
  apply test_regular Z enum surj big (forces_regular_l big zf φ ρ
    (fun t => incl_name sub.1 (names t))) hp
  intro H gen _
  obtain_dep ⟨j,inc⟩ := model Z O big sub gen
  let G := fun a => M.mem a B ∧ H a
  have each i := name_value_l (R := R) (z := B) (U := G) (names (.bound i))
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice each
  obtain_dep ⟨d,_⟩ := name_value_l (R := R) (z := B) (U := G) (names (.free 0))
  let η : Env (extension_l M zf B R B G) n := ⟨v,fun _ => d⟩
  obtain_dep ⟨q,gq⟩ := inc.generic.inhabited
  have sat := (forcing_closed_truth_l zf O inc.generic φ fc ρ η hv).mp ⟨q,gq,all q gq.1⟩
  have yes := (abs inc.zfc (preserves_zfc_l big Z gen) j inc.injective inc.full η).mp sat
  exact (forcing_closed_truth_l zf big gen φ fc ρ (image_env_l j η)
    (fun i => inc.names _ _ (hv i))).mpr yes

omit enum surj O big sub in
include Z in
theoremₛ change_free (fc : φ.FreeClosed) {η : Env M n}
    (same : ∀ i, ρ.bound i = η.bound i) :
    (∀ p, M.mem p D → p ≠ D → Forces_d M D V D φ ρ p) ↔
      (∀ p, M.mem p D → Forces_d M D V D φ η p) := by
  exact ⟨fun h p hp => (forces_env_l Z.1 φ fc ρ η same p).mp (h p hp (nz Z hp)),
    fun h p hp _ => (forces_env_l Z.1 φ fc ρ η same p).mpr (h p hp)⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
