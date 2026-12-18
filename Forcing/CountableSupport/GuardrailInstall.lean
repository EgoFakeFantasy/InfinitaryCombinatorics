import GuardrailRespects

/-! One and the same named preorder witnesses the chain condition, the top and all simultaneous trials. -/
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
/-- Turn a semantic construction into one admissible successor
of the internal adaptive schedule. -/
theoremₛ install (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (fixed₀ : Fixed_d pairs w b δ P Y A H W E T Q B) (hi : M.mem i δ)
    (debts : Ledger_d pairs w i b t P D V H B L) (seq : M.IsSequenceOfLength pairs S i)
    (term : Terminal_d pairs w b S i D V)
    (cp : Check_d M b P R) (ct : Check_d M b o t) (nw : Name_d M D N)
    (tag : Matrix.Triple_d M x R N t)
    (read : ∀ Ω, Generic_d M D V D Ω →
      let K₀ := extension_l M zf D V D Ω
      ∀ (e : M.Domain → K₀.Domain), (∀ v u, Check_d M b v u → Qval_d M D V D Ω u (e v)) →
        (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) → Function.Injective e →
        ∀ (ez : K₀.Models ZFC) (G' Q' : K₀.Domain), (∀ x, x ∈ G' ↔ ∃ p, Ω p ∧ e p = x) →
          Qval_d M D V D Ω N Q' →
          Respects_d (pairing ez) (e w) (e P) Q' (e o) (e Y) (e A) (e H) (e W) (e L) G') :
    Install_d pairs w b t P H B S x := by
  obtain_dep ⟨j,F,G,sj,it,hd,hv⟩ := term
  have row := it.1.stages i D V hd hv
  have na := check_name_l M (check_range_l M zf) row.base cp
  have nt := check_name_l M (check_range_l M zf) row.base ct
  refine ⟨i,D,V,R,N,seq,⟨j,F,G,sj,it,hd,hv⟩,tag,cp,?_,?_,fun _ hh _ _ _ pick =>
    good_at Z enum onto hw fixed₀ hi debts row nw read hh pick⟩
  · apply named_of_read Z enum onto row.order row.base na nw nt
    intro Ω gen gb a q y va vq vy
    obtain_dep ⟨e,chk,full,inj⟩ := check_map_l row.order zf gen gb
    obtain_dep ⟨τ,name⟩ := gname_exists_l zf row.base
    obtain_dep ⟨g,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) name.1
    have ok := read Ω gen e chk full inj (preserves_zfc_l row.order Z gen) g q
      (gname_value_l zf row.order gen name vg e chk) vq
    rw [qval_unique_l va (chk _ _ cp),qval_unique_l vy (chk _ _ ct)]
    exact ⟨ok.1,ok.2.1⟩
  apply ccc_of_read Z enum onto row.order row.base na nw
  intro Ω gen gb a q va vq
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l row.order zf gen gb
  obtain_dep ⟨τ,name⟩ := gname_exists_l zf row.base
  obtain_dep ⟨g,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) name.1
  have ez := preserves_zfc_l row.order Z gen
  have ok := read Ω gen e chk full inj ez g q (gname_value_l zf row.order gen name vg e chk) vq
  have nat := image_omega_l (hEN := ez.1) e inj full zf
    (internal_foundation_l row.order zf gen) hw
    (fun U => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) U (e w))
  rw [qval_unique_l va (chk _ _ cp)]
  exact ⟨e w,nat,ok.2.2.1⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
