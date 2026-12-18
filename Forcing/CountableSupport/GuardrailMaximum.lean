import GuardrailDemand

/-! One name handles every guardrail and an arbitrary further formula, even with new parameters. -/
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
theoremₛ choose_order (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (row : Row_stage_d M i D V b)
    (debts : Ledger_d pairs w i b t P D V H B L)
    (req : ∀ h, M.mem h H → ∀ X R S, Pick_d M L h X R S → Requests_d pairs w D V X R S)
    {n₀} (ψ₀ : UnarySchema n₀) (ρ₀ : Env M n₀) (names : ∀ j, Name_d M D (ρ₀.bound j))
    (solve : ∀ Ω, Generic_d M D V D Ω →
      let K₀ := extension_l M zf D V D Ω
      ∀ (e : M.Domain → K₀.Domain), (∀ v u, Check_d M b v u → Qval_d M D V D Ω u (e v)) →
        (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) → Function.Injective e →
        ∀ (ez : K₀.Models ZFC) (G' F' : K₀.Domain), (∀ x, x ∈ G' ↔ ∃ p, Ω p ∧ e p = x) →
          Bank_d (pairing ez) (e w) (e H) (e L) G' F' →
          ∀ ξ₀ : Env K₀ n₀, (∀ j, Qval_d M D V D Ω (ρ₀.bound j) (ξ₀.bound j)) →
          ∃ q, Preord_d K₀ (e P) q ∧ Top_d (M := K₀) (e P) q (e o) ∧
            Ccc_d K₀ (pairing ez) (e w) (e P) q (e P) ∧
            Handles_d (pairing ez) (e w) (e P) q (e Y) (e A) (e H) (e W) F' ∧ ψ₀.denote ξ₀ q) :
    ∃ N, Name_d M D N ∧ ∀ Ω, Generic_d M D V D Ω →
      let K₀ := extension_l M zf D V D Ω
      ∀ (e : M.Domain → K₀.Domain), (∀ v u, Check_d M b v u → Qval_d M D V D Ω u (e v)) →
        (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) → Function.Injective e →
        ∀ (ez : K₀.Models ZFC) (G' Q' : K₀.Domain), (∀ x, x ∈ G' ↔ ∃ p, Ω p ∧ e p = x) →
          Qval_d M D V D Ω N Q' →
          ∀ ξ₀ : Env K₀ n₀, (∀ j, Qval_d M D V D Ω (ρ₀.bound j) (ξ₀.bound j)) →
          Respects_d (pairing ez) (e w) (e P) Q' (e o) (e Y) (e A) (e H) (e W) (e L) G' ∧
            ψ₀.denote ξ₀ Q' := by
  obtain_dep ⟨dw,cw,nw₀,_⟩ := zf_check_l M zf row.base w
  obtain_dep ⟨dP,cP,nP,_⟩ := zf_check_l M zf row.base P
  obtain_dep ⟨do₀,co,no₀,_⟩ := zf_check_l M zf row.base o
  obtain_dep ⟨dY,cY,nY,_⟩ := zf_check_l M zf row.base Y
  obtain_dep ⟨dA,cA,nA,_⟩ := zf_check_l M zf row.base A
  obtain_dep ⟨dH,cH,nH,_⟩ := zf_check_l M zf row.base H
  obtain_dep ⟨dW,cW,nW,_⟩ := zf_check_l M zf row.base W
  obtain_dep ⟨dL,cL,nL,_⟩ := zf_check_l M zf row.base L
  obtain_dep ⟨τ,name⟩ := gname_exists_l zf row.base
  let η₀ := expand ρ₀ dw dP do₀ dY dA dH dW dL τ
  have named : ∀ j, Name_d M D (η₀.bound j) :=
    Fin.cases name.1 (Fin.cases nL (Fin.cases nW
      (Fin.cases nH (Fin.cases nA (Fin.cases nY
      (Fin.cases no₀ (Fin.cases nP (Fin.cases nw₀ names))))))))
  obtain_dep ⟨N,nw,read⟩ := Submatrix.select Z enum onto row.order row.base row.top
    (demand ψ₀) η₀ named (by
      intro Ω gen ξ val
      have ez := preserves_zfc_l row.order Z gen
      obtain_dep ⟨e,chk,full,inj⟩ := check_map_l row.order zf gen
        (at_top row.order row.base row.top gen)
      have nat := image_omega_l (hEN := ez.1) e inj full zf
        (internal_foundation_l row.order zf gen) hw
        (fun U => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) U (e w))
      have gr := gname_value_l zf row.order gen name (val 0) e chk
      obtain_dep ⟨F',bank'⟩ := fund Z ez e inj full row.order gen gr hw nat debts req
      obtain_dep ⟨q,pre,top,cc,handles,extra⟩ := solve Ω gen e chk full inj ez _ F' gr bank'
        (strip ξ) (fun j => val ⟨j.val+9,by omega⟩)
      refine ⟨q,(demand_iff ez ψ₀ ξ q).mpr ⟨?_,extra⟩⟩
      rw [qval_unique_l (val 8) (chk _ _ cw),
        qval_unique_l (val 7) (chk _ _ cP),
        qval_unique_l (val 6) (chk _ _ co),
        qval_unique_l (val 5) (chk _ _ cY),
        qval_unique_l (val 4) (chk _ _ cA),
        qval_unique_l (val 3) (chk _ _ cH),
        qval_unique_l (val 2) (chk _ _ cW),
        qval_unique_l (val 1) (chk _ _ cL)]
      exact ⟨pre,top,cc,F',bank',handles⟩)
  refine ⟨N,nw,?_⟩
  intro Ω gen K₀ e chk _ _ ez G' Q' gr val ξ₀ vs
  obtain_dep ⟨G,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) name.1
  have eq := ez.1.eq_of_same_members G G' fun x =>
    (gname_value_l zf row.order gen name vg e chk x).trans (gr x).symm
  subst G
  exact (expanded ez ψ₀ ξ₀).mp (read Ω gen (expand ξ₀ (e w) (e P) (e o) (e Y) (e A) (e H) (e W) (e L) G')
    (Fin.cases vg (Fin.cases (chk _ _ cL)
      (Fin.cases (chk _ _ cW) (Fin.cases (chk _ _ cH)
      (Fin.cases (chk _ _ cA) (Fin.cases (chk _ _ cY)
      (Fin.cases (chk _ _ co) (Fin.cases (chk _ _ cP)
      (Fin.cases (chk _ _ cw) vs))))))))) Q' val)

end Guardrail
end InfinitaryCombinatorics.CountableSupport
