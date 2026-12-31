import PredictionSystems
import DiagramAvoidance
import DiagramLayout
import PredictionNull

/-! The four response principles supply LCU for the four exact systems in the suborder theorem. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Prediction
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
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Escape
local_alias "says" => Escape.Says_d M
open DiagramCodes InternalRelation
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Systems_d / systems_m () in M using I₀ :=
  ⟪∀ w N c h, Layout_d(w,N,c,h) → (∃ A B C, Tests_d(w,h,A,B,C)) ∧
    ∀ A B C, Tests_d(w,h,A,B,C) →
    Alphabet_d(w,A) ∧ Alphabet_d(w,B) ∧ Alphabet_d(w,C) ∧ Compact_d(w,B) ∧
      Compact_d(w,C) ∧ ∀ κ, Target_d(w,κ) →
        (Victory_d(w,κ,A) → RealTail_d[difference] (w,N,N,κ)) ∧
        ((∃ f, Guardrail.escapes_sat_l(w,κ,f)) → RealTail_d[domination] (w,N,N,κ)) ∧
        (Victory_d(w,κ,B) → RealTail_d[avoidance] (c,N,w,κ)) ∧
        (Victory_d(w,κ,C) → RealTail_d[localization] (h,N,N,κ))⟫

noncomputable def systems : Sentence := ⟨systems_m,systems_m_freeClosed⟩

theoremₛ realizes_systems : Systems_d pairs := by
  intro w N c h params
  obtain_dep ⟨hw,rect,⟨E,J,tag,alpha,part⟩,fh,_⟩ := params
  refine ⟨tests Z hw fh,fun A B C code => ?_⟩
  have full := match_alphabet Z (fun i hi => ⟨w,code.1 i hi⟩)
  have pref := prefix_tests Z code.2.1
  have loc := width_tests Z hw fh code.2.2
  obtainₛ P,power := ⟪𝒫(w)⟫
  refine ⟨full,pref.1,loc.1,pref.2,loc.2,fun κ target => ?_⟩
  refine ⟨fun win => real_tail Z (presents_difference Z rect)
    (difference_tail Z hw target code.1 win),?_,?_,?_⟩
  · rintro ⟨_,esc⟩
    exact real_tail Z (presents_domination Z hw rect) (domination_tail Z esc)
  · exact fun win => real_tail Z (null_incidence Z hw rect power tag alpha part)
      (null_tail Z hw target power code.2.1 win)
  exact fun win => real_tail Z (presents_local Z hw rect fh)
    (local_tail Z hw target code.2.2 win)

theoremₛ derives_systems : Derives ZFC systems := by
  apply Values.derive_on_countable_grounds
  intro N C _ _ η
  exact (systems_sat_l (pairing C) C.1 η).mpr (realizes_systems C)

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
