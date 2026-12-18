import GuardrailPattern
import FrechetLinked

/-! From Δ-systems to sequences with escaping petals and fixed root. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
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
section
variable (M : Structure.{u})

/-- The root coordinates occur in every support. Each other
coordinate is absent on a final segment of the sequence. -/
set_predicate Drifts_d / drifts_m (w T R J) in M :=
  ⟪(∀ k ∈ w, ∀ p, entry_sat_l(k,p,J) → ∀ x ∈ R, entry_sat_l(p,x,T)) ∧
    ∀ x, x ∉ R → ∃ n ∈ w, ∀ k ∈ w, n ∈ k →
      ∀ p, entry_sat_l(k,p,J) → ¬ entry_sat_l(p,x,T)⟫

set_predicate Cluster_d / cluster_m (w D V J) in M :=
  ⟪∃ q ∈ D, ∀ r ∈ D, entry_sat_l(r,q,V) → ∀ n ∈ w, ∃ k ∈ w, n ∈ k ∧
    ∃ p, entry_sat_l(k,p,J) ∧ cmp_sat_l(D,V,D,r,p)⟫
end

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Limits_d / limits_m (w D V E H T Q) in M using I :=
  ⟪∀ h ∈ H, ∀ J R, Formula.satisfies_isFunctionFromTo_iff(J,w,E) →
    finite_sat_l(w,R) → Drifts_d(w,T,R,J) →
    (∀ k ∈ w, ∀ p, entry_sat_l(k,p,J) → Fits_d(T,Q,p,h)) → Cluster_d(w,D,V,J)⟫

/-- No injectivity of an enumeration of the linked set is
assumed. If a petal coordinate keeps returning, its condition
itself is a cluster point. -/
theoremₛ drift_or_cluster (hw : M.IsOmega w) (O : order D V D) (ed : M.MemberSubset E D)
    (pat : Pattern_d pairs w E H T Q P R) (fn : func J w P) :
    Drifts_d M w T R J ∨ Cluster_d M w D V J := by
  by_cases hit : Cluster_d M w D V J
  · exact .inr hit
  refine .inl ⟨fun _ _ p kp => pat.2.2.1 p (fn.output_mem_of_pairMember kp),fun x out => ?_⟩
  apply Classical.byContradiction
  intro no
  have often n (hn : M.mem n w) :
      ∃ k p, M.mem k w ∧ M.mem n k ∧ ent k p J ∧ ent p x T := by
    apply Classical.byContradiction
    intro none
    exact no ⟨n,hn,fun k hk nk p kp px => none ⟨k,p,hk,nk,kp,px⟩⟩
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨i,p,_,_,ip,px⟩ := often o ho
  have hp := fn.output_mem_of_pairMember ip
  refine hit ⟨p,ed p (pat.1 p hp),fun r hr rp n hn => ?_⟩
  obtain_dep ⟨j,q,hj,nj,jq,qx⟩ := often n hn
  have eq : p = q := Classical.byContradiction fun ne =>
    out (pat.2.2.2.1 p hp q (fn.output_mem_of_pairMember jq) ne x px qx)
  subst q
  exact ⟨j,hj,nj,p,jq,r,⟨hr,nz Z hr,O.refl r hr⟩,rp⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
