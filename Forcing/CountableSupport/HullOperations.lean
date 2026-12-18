import HullReflection

/-! Combining arbitrary bounded families of closure operations. -/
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
variable (I : kpair_convention_l.Interpretation M) in
set_predicate Response_d / response_m (θ A F Y) in M using I :=
  ⟪Outputs_d(θ,F,A,Y)⟫

/-- A whole family of operations may be imposed at once.
The bound on the number of outputs and the arity at which
stability is read are independent. -/
theoremₛ union_rules (hw : M.IsOmega w) (big : M.IsInfiniteCardinal pairs w θ)
    (size : card R θ) (all : ∀ F, M.mem F R → Rule_d pairs θ F) :
    ∃ U, Rule_d pairs θ U ∧ ∀ μ H, Stable_d pairs μ U H →
      ∀ F, M.mem F R → Stable_d pairs μ F H := by
  obtainₛ U,un := ⟪⋃R⟫
  refine ⟨U,?_,?_⟩
  case refine_2 =>
    rintro μ H st F hf A sub sm y ⟨z,tag,hz⟩
    exact st A sub sm y ⟨z,tag,(un z).mpr ⟨F,hf,hz⟩⟩
  intro A sa
  let ρ := ((Definable.nilEnv θ).push θ).push A
  let φ : BinarySchema 2 := {
    code := closedₛ response_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel F Y : φ.denote ρ F Y ↔ Response_d pairs θ A F Y :=
    readₛ response_sat_l pairs Z.1 ((ρ.push F).push Y)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,f,fn,pick⟩ := ZFC.collect_choice_l pairs Z φ ρ R (by
    intro F hf
    obtain_dep ⟨Y,h⟩ := all F hf A sa
    exact ⟨Y,(rel F Y).mpr h⟩)
  obtainₛ T,ran := ⟪ranₛ(f)⟫
  obtainₛ W,merge := ⟪⋃T⟫
  refine ⟨W,?_,?_⟩
  · apply ZFC.infinite_union_l pairs Z hw big (small_range Z big.1.1 size fn.1 fn.2.1 ran) merge
    intro Y hy
    obtain_dep ⟨F,fy⟩ := (ran Y).mp hy
    exact ((rel F Y).mp (pick F Y fy)).1
  rintro y ⟨z,tag,hz⟩
  obtain_dep ⟨F,hf,zf'⟩ := (un z).mp hz
  obtain_dep ⟨Y,_,fy⟩ := fn.2.2 F hf
  exact (merge y).mpr ⟨Y,(ran Y).mpr ⟨F,fy⟩,((rel F Y).mp
    (pick F Y fy)).2 y ⟨z,tag,zf'⟩⟩

theoremₛ merge_rules (hw : M.IsOmega w) (big : M.IsInfiniteCardinal pairs w θ)
    (left : Rule_d pairs θ F) (right : Rule_d pairs θ G) :
    ∃ U, Rule_d pairs θ U ∧ ∀ μ H, Stable_d pairs μ U H →
      Stable_d pairs μ F H ∧ Stable_d pairs μ G H := by
  obtain_dep ⟨P,p,sp⟩ := singleton_small Z hw big F
  obtain_dep ⟨R,sr,r⟩ := marker Z hw big sp G
  obtain_dep ⟨U,rule,ok⟩ := union_rules Z hw big sr (by
    intro K hk
    rcases (r K).mp hk with h | e
    · exact ((p K).mp h).symm ▸ left
    exact e.symm ▸ right)
  exact ⟨U,rule,fun μ H st => ⟨ok μ H st F ((r F).mpr (.inl ((p F).mpr rfl))),
    ok μ H st G ((r G).mpr (.inr rfl))⟩⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
