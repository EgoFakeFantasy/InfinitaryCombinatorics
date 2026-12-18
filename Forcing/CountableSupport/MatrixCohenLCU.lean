import MatrixForces

/-! Cohen matrices force simultaneous strong families and LCU witnesses. -/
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

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
local_alias "fin" => Finite_d pairs
local_alias "prod" => M.IsCartesianProduct pairs
variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate CohenFamily_d / cohenFamily_m () in M using I, hE :=
  ⟪∀ γ, Formula.satisfies_isOrdinal_iff(γ) →
    ∃ w P Q r b δ A T t W X L F G D V, Formula.satisfies_isOmega_iff(w) ∧
      cohen_sat_l(w,P,Q) ∧ top_sat_l(P,Q,r) ∧ Formula.satisfies_isSuccessor_iff(δ,γ) ∧
      check_sat_l(b,P,A) ∧ check_sat_l(b,Q,T) ∧ check_sat_l(b,r,t) ∧ Constant_d(W,γ,A,T,t) ∧
      Formula.satisfies_isPowerSet_iff(X,W) ∧ Grid_d(w,b,δ,X,L) ∧ Executed_d(w,b,δ,L) ∧
      SupportsMaps_d(w,b,W,L) ∧ Axes_d(b,W,L) ∧ Cell_d(L,W,F,G) ∧
      entry_sat_l(γ,D,F) ∧ entry_sat_l(γ,V,G) ∧ ccc_sat_l(w,D,V,D) ∧
      ∀ c d, check_sat_l(b,w,c) → check_sat_l(b,γ,d) → witnessCheck_sat_l(D,V,b,c,d)⟫

noncomputable def cohenFamily : Sentence := ⟨cohenFamily_m,cohenFamily_m_freeClosed⟩

/-- Any ordinal length. All smaller internal infinite cardinals
share one sequence, as do all initial segments of uncountable
cofinality. No ground cardinal arithmetic is required. -/
theoremₛ derives_cohen_family : Derives ZFC cohenFamily := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  apply (cohenFamily_sat_l I C.1 η).mpr
  intro γ og
  rcases cohen_box C γ og with
    ⟨w,P,Q,r,b,δ,A,T,t,W,X,L,F,G,D,V,spec,top,s,cy,box,supp,axes⟩
  obtain_dep ⟨E,free⟩ := letter_book C box.omega spec
  exact ⟨w,P,Q,r,b,δ,A,T,t,W,X,L,F,G,D,V,box.omega,spec,top,s,box.ca,box.ct,cy,
    box.schedule,box.power,box.matrix,box.exec,supp,axes,box.top,box.hd,box.hv,Box.ccc C box,
    fun _ _ => forces_witness C enum onto box og free⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
