import PredictionLocal
import PredictionPrefix
import PredictionWidthImage

/-! The three prediction alphabets can be chosen simultaneously in the ground. -/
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
section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate Tests_d / tests_m (w h A B C) in M using I₀ :=
  ⟪MatchAll_d(w,A) ∧
    (∃ D E f a, (∀ s, s ∈ D ↔ s ⊆ w ∧ finite_sat_l(w,s)) ∧
      Formula.satisfies_isInjectionFromTo_iff(E,D,w) ∧
      Formula.satisfies_isFunctionFromTo_iff(f,w,w) ∧
      (∀ i m, entry_sat_l(i,m,f) → Formula.satisfies_isSuccessor_iff(m,i)) ∧
      Narrow.positive_sat_l(w,a) ∧
      (∀ i b, entry_sat_l(i,b,a) → CantorMass.alphabet_sat_l(f,E,i,b)) ∧
      MatchBelow_d(w,B,a)) ∧
    Widths_d(w,h,C)⟫

variable (ψ₀ : BinarySchema 1) in
set_predicate RealTail_d / realTail_m (c N L κ) in M using I₀,ψ₀ :=
  ⟪∃ X Y R, Formula.satisfies_isPowerSet_iff(X,N) ∧ Formula.satisfies_isPowerSet_iff(Y,L) ∧
    Represents_d(c,X,Y,R) ∧ Cones.lcu_sat_l(X,Y,R,κ)⟫
end

theoremₛ tests (hw : M.IsOmega w) (fh : func h w w) :
    ∃ A B C, Tests_d pairs w h A B C := by
  obtain_dep ⟨A,a⟩ := all_matches Z hw
  obtain_dep ⟨B,b⟩ := prefixes Z hw
  obtain_dep ⟨C,c⟩ := widths Z fh
  exact ⟨A,B,C,a,b,c⟩

theoremₛ image_tests {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC)
    (e₀ : M.Domain → K₀.Domain) (inj : Function.Injective e₀)
    (full : ∀ a y, K₀.mem y (e₀ a) ↔ ∃ t, M.mem t a ∧ e₀ t = y)
    (hw : M.IsOmega w) (fh : func h w w) (code : Tests_d pairs w h A B C) :
    Tests_d (pairing C₀) (e₀ w) (e₀ h) (e₀ A) (e₀ B) (e₀ C) :=
  ⟨image_all Z C₀ e₀ inj full code.1,image_prefixes Z C₀ e₀ inj full hw code.2.1,
    image_widths Z C₀ e₀ inj full hw fh code.2.2⟩

theoremₛ real_tail {S₀ : InternalRelation M} {ψ₀ : BinarySchema 1}
    (present : Presents Z ψ₀ c N L S₀) (win : Tail pairs S₀ κ) :
    RealTail_d pairs ψ₀ c N L κ := by
  obtainₛ X,px := ⟪𝒫(N)⟫
  obtainₛ Y,py := ⟪𝒫(L)⟫
  obtain_dep ⟨R,code⟩ := graph Z ψ₀ c X Y
  exact ⟨X,Y,R,px,py,code,transfer Z (present X Y R px py code).2 win⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
