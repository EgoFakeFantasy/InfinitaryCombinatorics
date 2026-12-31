import GuardrailSparse
import GuardrailStamps

/-! Bound the supports used at a fixed trial, including at countable cofinality. -/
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
open FilterZF
variable (M : Structure.{u}) in
set_predicate Limited_d / limited_m (α J k y H) in M :=
  ⟪∀ a, kpair_sat_l(a,y,k) → ∀ i ∈ α, ∀ z, Letter_d(J,i,a,z) → i ∈ H⟫

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Thin_d / thin_m (w δ X J) in M using I₀ :=
  ⟪∀ y ∈ X, ∀ k ∈ w, ∃ H, finite_sat_l(w,H) ∧ Limited_d(δ,J,k,y,H)⟫

/-- Bound all coordinates used by one fixed trial on a finite
family. No cofinality restriction is imposed on the limit. -/
theoremₛ bounded_trial (hw : M.IsOmega w) (lim : M.IsLimitOrdinal α) (hi : M.mem i α)
    (incl : M.MemberSubset α δ) (thin' : Thin_d pairs w δ X J) (hk : M.mem k w)
    (ax : M.MemberSubset A X) (fa : fin w A) :
    ∃ β, M.mem β α ∧ M.mem i β ∧ ∀ y, M.mem y A → Limited_d M α J k y β := by
  have sup : M.IsUnionOf α α :=
    fun x => ⟨lim.2.2 x,fun ⟨y,hy,xy⟩ => lim.1.transitive y hy x xy⟩
  let ρ := (((Definable.nilEnv w).push α).push J).push k
  let φ : BinarySchema 3 := {
    code := closedₛ limited_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel y H : φ.denote ρ y H ↔ Limited_d M α J k y H :=
    readₛ limited_sat_l M Z.1 ((ρ.push y).push H)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := α) (by
    intro y hy
    obtain_dep ⟨H,fh,all⟩ := thin' y (ax y hy) k hk
    obtainₛ U,cut := ⟪x ∈ H | x ∈ α⟫
    have fu := ZF.finite_subset_l pairs zf fh (fun x hx => ((cut x).mp hx).1)
    obtain_dep ⟨u,hu,bound⟩ := ZF.finite_union_bound_l pairs zf hw lim.1 sup lim.2.1 fu
      (fun x hx => ((cut x).mp hx).2)
    exact ⟨u,hu,(rel y u).mpr fun a tag j hj z az =>
      bound j ((cut j).mpr ⟨all a tag j (incl j hj) z az,hj⟩)⟩)
  obtainₛ R,ran := ⟪ranₛ(f)⟫
  obtain_dep ⟨n,hn,sz⟩ := fa
  have fr : fin w R := ⟨n,hn,small_range Z ((hw.isOrdinal kp).mem hn) sz fn.1 fn.2.1 ran⟩
  obtain_dep ⟨U,add⟩ := insert_one Z R i
  obtain_dep ⟨β,hβ,ub⟩ := ZF.finite_union_bound_l pairs zf hw lim.1 sup lim.2.1
    (ZF.finite_insert_l pairs zf hw fr add) (by
      intro j hj
      rcases (add j).mp hj with jr | rfl
      · obtain_dep ⟨_,yj⟩ := (ran j).mp jr
        exact fn.output_mem_of_pairMember yj
      exact hi)
  refine ⟨β,hβ,ub i ((add i).mpr (Or.inr rfl)),?_⟩
  intro y hy a tag l hl z az
  obtain_dep ⟨j,_,yj⟩ := fn.2.2 y hy
  exact (lim.1.mem hβ).transitive j (ub j ((add j).mpr (Or.inl ((ran j).mpr ⟨y,yj⟩))))
    l ((rel y j).mp (law _ _ yj) a tag l hl z az)

end Guardrail
end InfinitaryCombinatorics.CountableSupport
