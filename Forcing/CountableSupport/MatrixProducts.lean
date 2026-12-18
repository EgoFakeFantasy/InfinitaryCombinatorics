import MatrixConstant

/-! Power-set matrices of finite-support iterations of a fixed checked factor. -/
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
/-- A row for every choice of coordinates, including the empty
row and the full row. The final column is indexed by γ. -/
set_predicate Products_d / products_m (w γ P Q r) in M using I, hE :=
  ⟪∃ b δ A T t S X L, (∀ x, ¬ x ∈ b) ∧ Formula.satisfies_isSuccessor_iff(δ,γ) ∧
    check_sat_l(b,P,A) ∧ check_sat_l(b,Q,T) ∧ check_sat_l(b,r,t) ∧ Constant_d(S,γ,A,T,t) ∧
    Formula.satisfies_isPowerSet_iff(X,S) ∧ Grid_d(w,b,δ,X,L) ∧ Executed_d(w,b,δ,L) ∧
    ∀ Y, Y ⊆ γ → ∃ U F G D V, Cell_d(L,U,F,G) ∧ Constant_d(U,Y,A,T,t) ∧
      entry_sat_l(γ,D,F) ∧ entry_sat_l(γ,V,G) ∧ ccc_sat_l(w,D,V,D)⟫

theoremₛ products (hw : M.IsOmega w) (og : ord γ) (pre : Preord_d M P Q)
    (top : Top_d (M := M) P Q r) (link : Linked_d pairs w P Q) : Products_d pairs w γ P Q r := by
  obtain_dep ⟨b,_,_,empty,zero,_⟩ := row_zero_l M zf
  obtainₛ δ,succ := ⟪succₛ(γ)⟫
  have hd := KP.successor_isOrdinal kp og succ
  obtain_dep ⟨A,ca,_⟩ := zf_check_l M zf zero.base P
  obtain_dep ⟨T,ct,_⟩ := zf_check_l M zf zero.base Q
  obtain_dep ⟨t,cy,_⟩ := zf_check_l M zf zero.base r
  obtain_dep ⟨S,plan⟩ := constant Z γ A T t
  obtainₛ X,power := ⟪𝒫(S)⟫
  have sat := FirstOrderSemantics.sound_l Z derives_ground
  rw [Structure.satisfiesSentence_iff] at sat
  obtain_dep ⟨L,mat,exec⟩ := (groundLaw_sat_l pairs Z.1 (Definable.nilEnv w)).mp (sat (fun _ => w))
    w b δ S X hw empty hd plan.1 (constant_ground Z plan pre top link ca ct cy) power
  refine ⟨b,δ,A,T,t,S,X,L,empty,succ,ca,ct,cy,plan,power,mat,exec,?_⟩
  intro Y sub
  obtain_dep ⟨U,us,h⟩ := constant_subset Z plan sub
  obtain_dep ⟨F,G,c⟩ := (mat.2.1 U ((power U).mpr us)).2
  have sys := ((mat.2.2.1 U F G).mp c).2.1
  obtain_dep ⟨D,hd⟩ := (sys.conditions.2.2 γ).mp succ.predecessor_mem
  obtain_dep ⟨V,hv⟩ := (sys.relations.2.2 γ).mp succ.predecessor_mem
  exact ⟨U,F,G,D,V,c,h,hd,hv,(exec U F G c).2.2 γ D V hd hv⟩

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate ProductLaw_d / productLaw_m () in M using I, hE :=
  ⟪∀ w γ P Q r, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isOrdinal_iff(γ) →
    preord_sat_l(P,Q) → top_sat_l(P,Q,r) → Linked_d(w,P,Q) → Products_d(w,γ,P,Q,r)⟫

noncomputable def productLaw : Sentence := ⟨productLaw_m,productLaw_m_freeClosed⟩

theoremₛ derives_products : Derives ZFC productLaw := by
  apply Values.derive_on_countable_grounds
  intro N C _ _ η
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  exact (productLaw_sat_l I C.1 η).mpr fun _ _ _ _ _ => products C

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate CohenLaw_d / cohenLaw_m () in M using I, hE :=
  ⟪∀ γ, Formula.satisfies_isOrdinal_iff(γ) → ∃ w P Q r, Formula.satisfies_isOmega_iff(w) ∧
    cohen_sat_l(w,P,Q) ∧ top_sat_l(P,Q,r) ∧ Products_d(w,γ,P,Q,r)⟫

noncomputable def cohenLaw : Sentence := ⟨cohenLaw_m,cohenLaw_m_freeClosed⟩

/-- A nontrivial matrix in the object theory, with no input
schedule, chain-condition hypothesis or iteration witness. -/
theoremₛ derives_cohen : Derives ZFC cohenLaw := by
  apply Values.derive_on_countable_grounds
  intro N C _ _ η
  have z := ZFC.models_zf_l C
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP z))
  apply (cohenLaw_sat_l I C.1 η).mpr
  intro γ og
  obtain_dep ⟨w,hw⟩ := ZF.exists_omega z
  obtain_dep ⟨P,Q,spec⟩ := cohen_spec_exists_l I z w
  obtain_dep ⟨pre,r,hr,h⟩ := cohen_spec_top_l I z spec
  exact ⟨w,P,Q,r,hw,spec,⟨hr,h⟩,products C hw og pre ⟨hr,h⟩
    (countable_linked C pre (cohen_countable C hw spec))⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
