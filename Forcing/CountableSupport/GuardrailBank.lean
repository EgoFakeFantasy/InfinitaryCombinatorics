import GuardrailLedger

/-! Choose one internal free ultrafilter per ground guardrail in the same extension. Each pays exactly the active debts of its own prefix. -/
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
set_predicate Funds_d / funds_m (w L G h U) in M using I₀ :=
  ⟪∀ X R S, Pick_d(L,h,X,R,S) → Charged_d(w,X,R,S,G,U)⟫

set_predicate Bank_d / bank_m (w H L G F) in M using I₀ :=
  ⟪(∃ Y, Formula.satisfies_isFunctionFromTo_iff(F,H,Y)) ∧
    ∀ h ∈ H, ∀ U, entry_sat_l(h,U,F) → Funds_d(w,L,G,h,U)⟫
end

theoremₛ bank (each : ∀ h, M.mem h H → ∃ U, Funds_d pairs w L G h U) :
    ∃ F, Bank_d pairs w H L G F := by
  let ρ := (((Definable.nilEnv w).push w).push L).push G
  let φ : BinarySchema 3 := {
    code := closedₛ funds_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel h U : φ.denote ρ h U ↔ Funds_d pairs w L G h U :=
    readₛ funds_sat_l pairs Z.1 ((ρ.push h).push U)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨Y,F,fn,law⟩ := ZFC.collect_choice_l pairs Z φ ρ H (by
    intro h hh
    obtain_dep ⟨U,u⟩ := each h hh
    exact ⟨U,(rel h U).mpr u⟩)
  exact ⟨F,⟨Y,fn⟩,fun h _ U hu => (rel h U).mp (law h U hu)⟩

variable {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC) (j₀ : M.Domain → K₀.Domain)
    (inj : Function.Injective j₀)
    (full : ∀ a y, K₀.mem y (j₀ a) ↔ ∃ x, M.mem x a ∧ j₀ x = y)
include Z C₀ inj full

theoremₛ image_pick (h₀ : Pick_d M L h X R S) :
    Pick_d K₀ (j₀ L) (j₀ h) (j₀ X) (j₀ R) (j₀ S) := by
  obtain_dep ⟨v,u,hv,key,tag⟩ := h₀
  exact ⟨j₀ v,j₀ u,(image_entry_iff_l j₀ inj full (KP.exists_pair kp) C₀.1 h v L).mp hv,
    image_kpair_l j₀ full key,image_kpair_l j₀ full tag⟩

theoremₛ fund (O : order D V D) (gen : Generic_d M D V D Ω)
    {G₀ : K₀.Domain} (read : ∀ x, K₀.mem x G₀ ↔ ∃ p, Ω p ∧ j₀ p = x)
    (hw : M.IsOmega w) (nat : K₀.IsOmega (j₀ w))
    (debts : Ledger_d pairs w i b t P D V H B L)
    (req : ∀ h, M.mem h H → ∀ X R S, Pick_d M L h X R S → Requests_d pairs w D V X R S) :
    ∃ F, Bank_d (pairing C₀) (j₀ w) (j₀ H) (j₀ L) G₀ F := by
  apply bank C₀
  intro a ha
  obtain_dep ⟨h,hh,rfl⟩ := (full H a).mp ha
  obtain_dep ⟨X,_,_,_,R,S,_,pick,_⟩ := debts.2 h hh
  obtain_dep ⟨U,ok⟩ := charge_generic Z C₀ j₀ inj full O gen read hw nat (req h hh X R S pick)
  refine ⟨U,?_⟩
  rintro x r s ⟨v,u,hv,key,tag⟩
  obtain_dep ⟨h',v',hv',eq,rfl⟩ := image_entry_pull_l kp C₀.1 j₀ inj full hv
  have eq' := inj eq
  subst h'
  obtain_dep ⟨x',u',key',rfl,rfl⟩ := image_kpair_pull_l kp C₀.1 j₀ inj full key
  obtain_dep ⟨r',s',tag',rfl,rfl⟩ := image_kpair_pull_l kp C₀.1 j₀ inj full tag
  obtain ⟨rfl,rfl,rfl⟩ := pick_unique debts.1 pick ⟨v',u',hv',key',tag'⟩
  exact ok

end Guardrail
end InfinitaryCombinatorics.CountableSupport
