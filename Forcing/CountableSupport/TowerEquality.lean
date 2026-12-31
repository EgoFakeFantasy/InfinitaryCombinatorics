import TowerAsymmetric
import TowerGap

/-! The pseudointersection and tower numbers agree in ZFC.

The finite-table proof parallels Invariants.PseudoTower. Compare Ulrich,
A streamlined proof of 𝔭 = 𝔱, §§2–4. The asymmetric case here uses
pairwise minimum bounds instead of an ultraproduct. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Towers
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N μ θ κ o η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "inf" => Sp_inf_d pairs w
local_alias "fe" => Fe_subset_d pairs w
local_alias "seq" => fun F i => M.IsSetFunction pairs F ∧ M.IsDomainOf pairs i F
local_alias "along" => Along pairs w
local_alias "sub" => M.MemberSubset

/-- Build the required strict tower at the original minimum. -/
theoremₛ tower_at_p (hw : M.IsOmega w) (pn : PAt_d pairs w p) : TAt_d pairs w p := by
  refine ⟨pn.1,?_,fun μ hμ S small tower => pn.2.2 μ hμ S small (centered Z hw tower)⟩
  apply Classical.byContradiction
  intro none
  have closed : Closed pairs w p := fun S size tower => none ⟨S,size,tower⟩
  obtain_dep ⟨A,H,s,R,mark,hs,paths,cross,miss⟩ := gap Z hw pn closed
  exact miss (interpolate Z hw pn closed hs mark paths cross)

theoremₛ t_le_p (hw : M.IsOmega w) (pn : PAt_d pairs w p) (tn : TAt_d pairs w t) : sub t p := by
  rcases KP.ordinal_trichotomy_l kp tn.1.1 pn.1.1 with eq | lt | gt
  · subst t
    exact fun _ => id
  · exact pn.1.1.transitive.memberSubset lt
  obtain_dep ⟨S,size,tower⟩ := (tower_at_p Z hw pn).2.1
  exact (tn.2.2 p gt S size tower).elim

theoremₛ p_eq_t (hw : M.IsOmega w) (pn : PAt_d pairs w p) (tn : TAt_d pairs w t) : p = t :=
  sub_eq Z (p_le_t Z hw pn tn) (t_le_p Z hw pn tn)

theoremₛ p_iff_t (hw : M.IsOmega w) (p : M.Domain) :
    PAt_d pairs w p ↔ TAt_d pairs w p := by
  refine ⟨tower_at_p Z hw,?_⟩
  intro tn
  obtain_dep ⟨q,_,_,qn,_⟩ := exists_numbers Z hw
  exact p_eq_t Z hw qn tn ▸ qn

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PseudoTower_d / pseudoTower_m () in M using I :=
  ⟪∀ w, Formula.satisfies_isOmega_iff(w) →
    (∃ p, pAt_sat_l(w,p) ∧ tAt_sat_l(w,p)) ∧
    (∀ p, pAt_sat_l(w,p) ↔ tAt_sat_l(w,p)) ∧
    ∀ p t, pAt_sat_l(w,p) → tAt_sat_l(w,t) → p = t⟫

noncomputable def pseudoTower : Sentence := ⟨pseudoTower_m,pseudoTower_m_freeClosed⟩

/-- The Malliaris–Shelah equality in the original object theory. -/
theoremₛ derives_pseudoTower : Derives ZFC pseudoTower := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N C
  rw [Structure.satisfiesSentence_iff]
  intro f
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  apply (pseudoTower_sat_l I C.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr
  intro w hw
  obtain_dep ⟨p,_,_,pn,_⟩ := exists_numbers C hw
  refine ⟨⟨p,pn,tower_at_p C hw pn⟩,p_iff_t C hw,?_⟩
  intro a b pa tb x
  rw [p_eq_t C hw pa tb]

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
