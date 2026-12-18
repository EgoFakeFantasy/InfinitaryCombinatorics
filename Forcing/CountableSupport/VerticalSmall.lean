import VerticalDensity
import CofinalBounds
import YesMetaZFC.Model.Forcing.Stage.AntichainChoice

/-! Internal chain bounds and choice of a common support row. -/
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

section
variable (I : kpair_convention_l.Interpretation M)

/-- For a cardinal θ this is precisely size strictly below θ.
The proof uses two bounds in succession and needs no regularity. -/
set_predicate Short_d / short_m (θ A) in M using I :=
  ⟪∃ μ ∈ θ, Formula.satisfies_cardinalLessOrEqual_iff(A,μ)⟫

set_predicate Directed_d / directed_m (θ Y) in M using I :=
  ⟪∀ H, H ⊆ Y → Short_d(θ,H) → ∃ U ∈ Y, ∀ V ∈ H, V ⊆ U⟫

set_predicate ChainAt_d / chainAt_m (θ D V) in M using I :=
  ⟪∀ A, antichain_sat_l(D,V,D,A) → Short_d(θ,A)⟫
end

theoremₛ chainAt_ccc (hw : M.mem w θ) (ccc : Ccc_d M pairs w D V D) : ChainAt_d pairs θ D V :=
  fun A ant => ⟨w,hw,ccc A ant⟩

/-- Bound one chosen row for each member of an internally small
set. Both collection and the range of the choice function are
computed in the ground model. -/
theoremₛ bound_choices (ot : ord θ) (dir : Directed_d pairs θ Y)
    (size : Short_d pairs θ A) {m} (φ : BinarySchema m) (ρ : Env M m)
    (total : ∀ p, M.mem p A → ∃ U, φ.denote ρ p U)
    (valid : ∀ p U, φ.denote ρ p U → M.mem U Y) :
    ∃ W, M.mem W Y ∧ ∀ p, M.mem p A → ∃ U, φ.denote ρ p U ∧ M.MemberSubset U W := by
  obtain_dep ⟨_,f,fn,law⟩ := ZFC.collect_choice_l pairs Z φ ρ A total
  obtainₛ H,ran := ⟪ranₛ(f)⟫
  have sub : M.MemberSubset H Y := by
    intro U hu
    obtain_dep ⟨p,pu⟩ := (ran U).mp hu
    exact valid p U (law p U pu)
  obtain_dep ⟨μ,hm,small⟩ := size
  have count := small_range Z (ot.mem hm) small fn.1 fn.2.1 ran
  obtain_dep ⟨W,hw,upper⟩ := dir H sub ⟨μ,hm,count⟩
  refine ⟨W,hw,?_⟩
  intro p hp
  obtain_dep ⟨U,_,pu⟩ := fn.2.2 p hp
  exact ⟨U,law p U pu,upper U ((ran U).mpr ⟨p,pu⟩)⟩

/- The union of a directed family is dense without any
cofinality restriction. Only the subsequent name theorem uses θ. -/
variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate VerticalLaw_d / verticalLaw_m () in M using I, hE :=
  ⟪∀ w b δ X L S F G Y, Formula.satisfies_isOmega_iff(w) → Grid_d(w,b,δ,X,L) →
    Cell_d(L,S,F,G) → Cover_d(S,X,Y) → Active_d(δ,b,Y,L) → ∀ i ∈ δ, Direct_d(Y,L,F,G,i)⟫

noncomputable def verticalLaw : Sentence := ⟨verticalLaw_m,verticalLaw_m_freeClosed⟩

theoremₛ derives_vertical : Derives ZFC verticalLaw := by
  apply Values.derive_on_countable_grounds
  intro N C _ _ η
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  exact (verticalLaw_sat_l I C.1 η).mpr fun _ _ _ _ _ _ _ _ _ hw mat c cv a _ =>
    direct C mat c cv hw a

end Matrix
end InfinitaryCombinatorics.CountableSupport
