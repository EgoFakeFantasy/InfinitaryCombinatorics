import ConeUpset

/-! Object ZFC uniformization of a forced choice of upper cutoffs. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Cones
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

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate GroundIndex_d / groundIndex_m () bound in M using I, hE :=
  ⟪∀ κ D V b X E c t A, Formula.satisfies_isOrdinal_iff(κ) →
    cond_order_sat_l(D,V,D) → b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,V)) →
    Matrix.chainAt_sat_l(κ,D,V) → Directed_d(X,E,κ) →
    check_sat_l(b,X,c) → check_sat_l(b,E,t) → name_sat_l(D,A) →
    force_all_anchor_sat_l[⟨rising_m (.bound 2) (.bound 1) .newest,
      rising_m_freeClosed _ _ _ rfl rfl rfl⟩] (rowₛ[A,t,c],D,V,D) →
    ∃ i ∈ X, ∀ p ∈ D, named_mem_sat_l(D,V,D,b,A,i,p)⟫

noncomputable def groundIndex : Sentence := ⟨groundIndex_m,groundIndex_m_freeClosed⟩

/-- Every name forced to meet the ground order in a nonempty
upward closed set contains a *fixed* old point with Boolean value one. -/
theoremₛ derives_ground_index : Derives ZFC groundIndex := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  apply (groundIndex_sat_l (pairing C) C.1 η).mpr
  intro κ D V b X E c t A k O base top cc dir cx ce na forced
  apply ground_index C enum onto k O base top cc dir na
  intro H gen L e chk full inj a va
  have Z₀ := ZFC.models_zf_l C
  let ξ := (⟨Surface.sp_cons a (Surface.sp_cons (e E) (Surface.sp_cons (e X) Fin.elim0)),
    fun _ => a⟩ : Env L 3)
  let ρ := (⟨Surface.sp_cons A (Surface.sp_cons t (Surface.sp_cons c Fin.elim0)),
    fun _ => D⟩ : Env N 3)
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have hp := gen.proper p gp
  have sat := (forcing_closed_truth_l Z₀ O gen (rising_m (.bound 2) (.bound 1) .newest)
    (rising_m_freeClosed _ _ _ rfl rfl rfl) ρ ξ
    (Fin.cases va (Fin.cases (chk E t ce) (Fin.cases (chk X c cx) (fun i => Fin.elim0 i))))).mp
    ⟨p,gp,forced p hp.1 hp.2⟩
  exact (rising_sat_l L (preserves_zfc_l O C gen).1 ξ (.bound 2) (.bound 1) .newest).mp sat

end Cones
end InfinitaryCombinatorics.CountableSupport
