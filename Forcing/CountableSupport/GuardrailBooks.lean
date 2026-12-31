import MatrixDecisions
import GuardrailResponses

/-! Choose the catalogs and both books simultaneously, before choosing the order at any stage. -/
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
section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Material_d / material_m (w b δ P W E T Q h v) in M using I₀ :=
  ⟪∃ X K J, Matrix.Triple_d(v,X,K,J) ∧ Catalog_d(w,E,T,Q,h,X) ∧
    Answers_d(w,b,P,W,h,X,δ,K) ∧ Sheets_d(w,b,P,δ,X,J)⟫

/-- B allocates one catalog and two books to each guardrail.
The domain is the ground H even if the continuation adds reals. -/
set_predicate Books_d / books_m (w b δ P W H E T Q B) in M using I₀ :=
  ⟪Plan_d(B) ∧ ∀ h ∈ H, ∃ X K J, Pick_d(B,h,X,K,J) ∧ Catalog_d(w,E,T,Q,h,X) ∧
    Answers_d(w,b,P,W,h,X,δ,K) ∧ Sheets_d(w,b,P,δ,X,J)⟫

set_predicate Fixed_d / fixed_m (w b δ P Y A H W E T Q B) in M using I₀ :=
  ⟪Family_d(w,δ,Y,H) ∧ Selector_d(w,H,P,Y,A,W) ∧ Rows_d(w,b,P,δ,E) ∧
    (∃ C, Static_d(δ,P,A,C) ∧ Palette_d(δ,P,Y,C) ∧ Tint_d(b,P,E,Y,C,T,Q)) ∧
    Books_d(w,b,δ,P,W,H,E,T,Q,B)⟫
end

theoremₛ books (w b δ P W H E T Q : M.Domain) :
    ∃ B, Books_d pairs w b δ P W H E T Q B := by
  let ρ := ((((((((Definable.nilEnv w).push w).push b).push δ).push P).push W).push E).push T).push Q
  let φ : BinarySchema 8 := {
    code := closedₛ material_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel h v : φ.denote ρ h v ↔ Material_d pairs w b δ P W E T Q h v :=
    readₛ material_sat_l pairs Z.1 ((ρ.push h).push v)
      (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨D,B,fn,law⟩ := ZFC.collect_choice_l pairs Z φ ρ H (by
    intro h _
    obtain_dep ⟨X,cat⟩ := catalog Z w E T Q h
    obtain_dep ⟨K,ans⟩ := answers Z w b P W h X δ
    obtain_dep ⟨J,sheet⟩ := sheets Z w b P δ X
    obtain_dep ⟨v,tag⟩ := triple Z X K J
    exact ⟨v,(rel h v).mpr ⟨X,K,J,tag,cat,ans,sheet⟩⟩)
  refine ⟨B,⟨?_,fn.1.2⟩,?_⟩
  · intro a ha
    obtain_dep ⟨h,v,key⟩ := fn.1.1 a ha
    obtain_dep ⟨X,K,J,⟨u,vx,uk⟩,_⟩ := (rel h v).mp (law h v ⟨a,key,ha⟩)
    exact ⟨h,v,X,u,K,J,key,vx,uk⟩
  intro h hh
  obtain_dep ⟨v,_,hv⟩ := fn.2.2 h hh
  obtain_dep ⟨X,K,J,⟨u,vx,uk⟩,ok⟩ := (rel h v).mp (law h v hv)
  exact ⟨X,K,J,⟨v,u,hv,vx,uk⟩,ok⟩

theoremₛ fixed (b : M.Domain) (paint : func A P Y) (family : Family_d pairs w δ Y H)
    (sel : Selector_d pairs w H P Y A W) : ∃ E T Q B, Fixed_d pairs w b δ P Y A H W E T Q B := by
  obtain_dep ⟨E,rows⟩ := pool Z w b P δ
  obtain_dep ⟨C,static,palette⟩ := constant_palette Z δ paint
  obtain_dep ⟨T,Q,tables⟩ := tint Z rows Y C
  obtain_dep ⟨B,all⟩ := books Z w b δ P W H E T Q
  exact ⟨E,T,Q,B,family,sel,rows,⟨C,static,palette,tables⟩,all⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
