import GuardrailBank
import GuardrailAmalgam

/-! From simultaneous limits in a prefix extension to the precise ground successor test. -/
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

set_predicate Handles_d / handles_m (w P Q Y A H W F) in M using I₀ :=
  ⟪(∀ c ∈ Y, Amalgam_d(w,P,Q,A,c)) ∧
    ∀ h ∈ H, ∀ U, entry_sat_l(h,U,F) → ∀ c ∈ Y, Settles_d(w,P,Q,A,c,W,h,U)⟫

/-- The order may be selected after the ultrafilters. Only its
carrier, distinguished top and color/limit labels have been fixed. -/
set_predicate Respects_d / respects_m (w P Q o Y A H W L G) in M using I₀ :=
  ⟪preord_sat_l(P,Q) ∧ top_sat_l(P,Q,o) ∧ ccc_sat_l(w,P,Q,P) ∧
    ∃ F, Bank_d(w,H,L,G,F) ∧ Handles_d(w,P,Q,Y,A,H,W,F)⟫
end

theoremₛ works (hw : M.IsOmega w)
    (ok : Respects_d pairs w P Q o Y A H W L G) (hh : M.mem h H) (hc : M.mem c Y)
    (one : Single_d M w X P S) (grade : Graded_d pairs w X R S P A c W h)
    (pick : Pick_d M L h X B T) : Works_d pairs w X B T R S P G Q := by
  obtain ⟨pre,top,_,F,⟨⟨_,fn⟩,funds⟩,merge,settle⟩ := ok
  obtain_dep ⟨U,_,hu⟩ := fn.2.2 h hh
  have ch := funds h hh U hu X B T pick
  exact ⟨U,ch,coordinate Z hw one grade (merge c hc) ((charged_iff Z).mp ch).1
    (settle h hh U hu c hc) pre top⟩

/-- All uses of the bank to check a particular named order may
use the bank *witnessing that order* in this generic. -/
theoremₛ good_at (enum : Nat → M.Domain) (onto : Function.Surjective enum) (hw : M.IsOmega w)
    (fixed₀ : Fixed_d pairs w b δ P Y A H W E T Q B) (hi : M.mem i δ)
    (debts : Ledger_d pairs w i b t P D V H B L)
    (row : Row_stage_d M i D V b) (nw : Name_d M D N)
    (read : ∀ Ω, Generic_d M D V D Ω →
      let K₀ := extension_l M zf D V D Ω
      ∀ (e : M.Domain → K₀.Domain), (∀ v u, Check_d M b v u → Qval_d M D V D Ω u (e v)) →
        (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) → Function.Injective e →
        ∀ (ez : K₀.Models ZFC) (G' Q' : K₀.Domain), (∀ x, x ∈ G' ↔ ∃ p, Ω p ∧ e p = x) →
          Qval_d M D V D Ω N Q' →
          Respects_d (pairing ez) (e w) (e P) Q' (e o) (e Y) (e A) (e H) (e W) (e L) G')
    (hh : M.mem h H) (pick : Pick_d M B h X K J) :
    Good_d pairs w i b t P D V X K J N := by
  obtain ⟨family,sel,rows,⟨C,static,_,paint⟩,plan,tables⟩ := fixed₀
  obtain_dep ⟨X',K',J',other,cat,ans,sheets'⟩ := tables h hh
  obtain ⟨rfl,rfl,rfl⟩ := pick_unique plan pick other
  obtain_dep ⟨X',K',J',I,D',V',ticket,debt,box,left,right⟩ := debts.2 h hh
  obtain ⟨rfl,rfl,rfl⟩ := pick_unique plan pick ticket
  obtain_dep ⟨R,rk,resp⟩ := ans i hi
  obtain_dep ⟨S,sj,sheet⟩ := sheets' i hi
  obtain_dep ⟨c,hc,ic⟩ := (family.1 h hh).2.2 i hi
  have grade := graded Z rows paint static cat family hh sel hi ic resp sheet
  have one := single Z rows cat sheet
  refine ⟨R,S,I,D',V',rk,sj,box,left,right,correct Z enum onto hw row.order row.base row.top nw
    one (persistent row.order right) ?_⟩
  intro Ω gen K₀ e chk full inj ez G' Q' val vq
  have nat := image_omega_l (hEN := ez.1) e inj full zf
    (internal_foundation_l row.order zf gen) hw
    (fun U => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) U (e w))
  exact works ez nat (read Ω gen e chk full inj ez G' Q' val vq)
    ((image_member_l e inj full).mpr hh) ((image_member_l e inj full).mpr hc)
    (image_single Z ez e inj full one) (image_graded Z ez e inj full grade)
    (image_pick Z ez e inj full debt)

end Guardrail
end InfinitaryCombinatorics.CountableSupport
