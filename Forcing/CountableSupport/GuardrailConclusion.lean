import GuardrailAssembly

/-! Finite-support iterations with local simultaneous ultrafilter tests. The same dense set works for every eligible regular cardinal. -/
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
open FilterZF Stem.Limit
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Iteration_d / iteration_m () in M using I₀ :=
  ⟪∀ w b t P E Y C H T Q δ F G, Formula.satisfies_isOmega_iff(w) →
    row_system_sat_l(δ,F,G,b) → row_system_supp_sat_l[false] (w,F) →
    Rows_d(w,b,P,δ,E) → Palette_d(δ,P,Y,C) → Tint_d(b,P,E,Y,C,T,Q) →
    Family_d(w,δ,Y,H) → Along_d(w,b,t,P,E,H,T,Q,δ,F,G) →
    ∀ α D V, entry_sat_l(α,D,F) → entry_sat_l(α,V,G) →
    ∃ U, Visible_d(b,t,E,D,V,U) ∧ dense_set_sat_l(D,V,D,U) ∧
      Limits_d(w,D,V,U,H,T,Q) ∧ ∀ κ μ, Target_d(w,κ) →
      Formula.satisfies_isInfiniteCardinal_iff(w,μ) → μ ∈ κ →
      Formula.satisfies_cardinalLessOrEqual_iff(Y,μ) → Knaster_d(w,κ,D,V,U)⟫

noncomputable def iteration : Sentence := ⟨iteration_m,iteration_m_freeClosed⟩

theoremₛ derives_iteration : Derives ZFC iteration := by
  apply Values.derive_on_countable_grounds
  intro M Z _ _ η
  apply (iteration_sat_l (pairing Z) Z.1 η).mpr
  intro w b t P E Y C H T Q δ F G hw sys fs rows palette paint family along α D V hd hv
  obtain_dep ⟨U,vis⟩ := visible Z b t E D V
  exact ⟨U,vis,row_dense Z hw sys fs rows paint family along hd hv vis,
    row_limits Z hw sys fs rows paint along hd hv vis,
    fun _ _ => row_knaster Z hw sys fs rows paint family along hd hv vis palette⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
