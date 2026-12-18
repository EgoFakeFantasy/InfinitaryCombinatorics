import VerticalCardinal
import MatrixProducts

/-! The Cohen matrix and uniform small supports in a single ZFC sentence. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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
set_predicate SupportedProducts_d / supportedProducts_m (w γ P Q r) in M using I, hE :=
  ⟪∃ b δ A T t S X L, (∀ x, ¬ x ∈ b) ∧ Formula.satisfies_isSuccessor_iff(δ,γ) ∧
    check_sat_l(b,P,A) ∧ check_sat_l(b,Q,T) ∧ check_sat_l(b,r,t) ∧ Constant_d(S,γ,A,T,t) ∧
    Formula.satisfies_isPowerSet_iff(X,S) ∧ Grid_d(w,b,δ,X,L) ∧ Executed_d(w,b,δ,L) ∧
    SupportsMaps_d(w,b,S,L)⟫

theoremₛ supported_products (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (pr : Products_d pairs w γ P Q r) :
    SupportedProducts_d pairs w γ P Q r := by
  rcases pr with ⟨b,δ,A,T,t,S,X,L,hb,hd,ca,ct,cy,c,power,mat,exec,_⟩
  exact ⟨b,δ,A,T,t,S,X,L,hb,hd,ca,ct,cy,c,power,mat,exec,
    bound_maps Z enum onto hw power mat exec⟩

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate CohenSupport_d / cohenSupport_m () in M using I, hE :=
  ⟪∀ γ, Formula.satisfies_isOrdinal_iff(γ) → ∃ w P Q r, Formula.satisfies_isOmega_iff(w) ∧
    cohen_sat_l(w,P,Q) ∧ top_sat_l(P,Q,r) ∧
    SupportedProducts_d(w,γ,P,Q,r)⟫

noncomputable def cohenSupport : Sentence := ⟨cohenSupport_m,cohenSupport_m_freeClosed⟩

/-- Construct the Cohen matrix of any ordinal length in the same
sentence as the support estimate for every one of its columns. -/
theoremₛ derives_cohen_support : Derives ZFC cohenSupport := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  have sat := FirstOrderSemantics.sound_l C derives_cohen
  rw [Structure.satisfiesSentence_iff] at sat
  apply (cohenSupport_sat_l I C.1 η).mpr
  intro γ og
  rcases (cohenLaw_sat_l I C.1 (Definable.nilEnv γ)).mp (sat (fun _ => γ)) γ og with
    ⟨w,P,Q,r,hw,spec,top,pr⟩
  exact ⟨w,P,Q,r,hw,spec,top,supported_products C enum onto hw pr⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
