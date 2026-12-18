import GuardrailMaximum

/-! An iterand construction need only work for arbitrary assigned free ultrafilters. The framework handles their dependence on previous stages. -/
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
set_predicate Available_d / available_m (w H F) in M using I₀ :=
  ⟪(∃ Y, Formula.satisfies_isFunctionFromTo_iff(F,H,Y)) ∧
    ∀ h ∈ H, ∀ U, entry_sat_l(h,U,F) → maximal_sat_d(w,U) ∧ (∀ E ∈ U, ¬ finite_sat_l(w,E))⟫

theoremₛ available {K₀ : Structure.{u}} (C₀ : K₀.Models ZFC) (e₀ : M.Domain → K₀.Domain)
    (inj : Function.Injective e₀)
    (full : ∀ a y, K₀.mem y (e₀ a) ↔ ∃ x, M.mem x a ∧ e₀ x = y)
    (debts : Ledger_d pairs w i b t P D V H B L) {F₀ G₀}
    (bank' : Bank_d (pairing C₀) (e₀ w) (e₀ H) (e₀ L) G₀ F₀) :
    Available_d (pairing C₀) (e₀ w) (e₀ H) F₀ := by
  refine ⟨bank'.1,?_⟩
  intro a ha U au
  obtain_dep ⟨h,hh,rfl⟩ := (full H a).mp ha
  obtain_dep ⟨X,_,_,_,R,S,_,pick,_⟩ := debts.2 h hh
  have ch := bank'.2 _ ((image_member_l e₀ inj full).mpr hh) U au _ _ _
    (image_pick Z C₀ e₀ inj full pick)
  exact ⟨ch.1,ch.2.1⟩

variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (fixed₀ : Fixed_d pairs w b δ P Y A H W E T Q B)
    (hi : M.mem i δ) (seq : M.IsSequenceOfLength pairs S i) (term : Terminal_d pairs w b S i D V)
    (cp : Check_d M b P R) (ct : Check_d M b o t)
include enum onto hw fixed₀ hi seq term cp ct

theoremₛ choose_stage (debts : Ledger_d pairs w i b t P D V H B L)
    (req : ∀ h, M.mem h H → ∀ X R S, Pick_d M L h X R S → Requests_d pairs w D V X R S)
    {n₀} (ψ₀ : UnarySchema n₀) (ρ₀ : Env M n₀) (names : ∀ j, Name_d M D (ρ₀.bound j))
    (solve : ∀ Ω, Generic_d M D V D Ω →
      let K₀ := extension_l M zf D V D Ω
      ∀ (e : M.Domain → K₀.Domain), (∀ v u, Check_d M b v u → Qval_d M D V D Ω u (e v)) →
        (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) → Function.Injective e →
        ∀ (ez : K₀.Models ZFC) (F' : K₀.Domain), Available_d (pairing ez) (e w) (e H) F' →
          ∀ ξ₀ : Env K₀ n₀, (∀ j, Qval_d M D V D Ω (ρ₀.bound j) (ξ₀.bound j)) →
          ∃ q, Preord_d K₀ (e P) q ∧ Top_d (M := K₀) (e P) q (e o) ∧
            Ccc_d K₀ (pairing ez) (e w) (e P) q (e P) ∧
            Handles_d (pairing ez) (e w) (e P) q (e Y) (e A) (e H) (e W) F' ∧ ψ₀.denote ξ₀ q) :
    ∃ x N, Install_d pairs w b t P H B S x ∧ Matrix.Triple_d M x R N t ∧
      Forces_d M D V D ψ₀.code.erase (ρ₀.push N) b := by
  obtain_dep ⟨j,F,G,sj,it,hd,hv⟩ := term
  have row := it.1.stages i D V hd hv
  obtain_dep ⟨N,nw,read⟩ := choose_order Z enum onto hw row debts req ψ₀ ρ₀ names
    (fun Ω gen e chk full inj ez _ F' _ bank' =>
      solve Ω gen e chk full inj ez F' (available Z ez e inj full debts bank'))
  obtain_dep ⟨x,tag⟩ := triple Z R N t
  refine ⟨x,N,install Z enum onto hw fixed₀ hi debts seq ⟨j,F,G,sj,it,hd,hv⟩ cp ct nw tag ?_,tag,?_⟩
  · intro Ω gen K₀ e chk full inj ez G' Q' gr vq
    have each l := name_value_l (R := V) (z := D) (U := Ω) (names l)
    obtain ⟨v,vs⟩ := Classical.axiomOfChoice each
    exact (read Ω gen e chk full inj ez G' Q' gr vq ⟨v,fun _ => G'⟩ vs).1
  apply forces_countable_l row.order zf enum onto ψ₀.code.erase ψ₀.code.closed
    (ρ₀.push N) (Fin.cases nw names) row.base (nz Z row.base)
  intro Ω gen gb ξ val
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l row.order zf gen gb
  obtain_dep ⟨τ,name⟩ := gname_exists_l zf row.base
  obtain_dep ⟨g,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) name.1
  let ξ₀ : Env (extension_l M zf D V D Ω) n₀ := ⟨fun j => ξ.bound j.succ,ξ.free⟩
  have extra := (read Ω gen e chk full inj (preserves_zfc_l row.order Z gen)
    g (ξ.bound 0) (gname_value_l zf row.order gen name vg e chk) (val 0)
    ξ₀ (fun j => val j.succ)).2
  have eq : ξ₀.push (ξ.bound 0) = ξ := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
  rw [← eq]
  exact (UnarySchema.denote_iff ψ₀ ξ₀ (ξ.bound 0)).mp extra

end Guardrail
end InfinitaryCombinatorics.CountableSupport
