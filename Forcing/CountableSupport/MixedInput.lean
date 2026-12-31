import MixedTag
import RestrictedSolution
import RestrictedRandomOffer

/-! Instantiate the three small forcing requests in every prefix extension using the scheduled family. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Preliminary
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
variable {π ℓ ν₀ ν₁ ν₂ ν₃ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ : M.Domain}
open Bookkeeping
local_alias "key" => Matrix.Triple_d M
variable {P₀ R₀ T₀ B₀ A₀ Q₀ F₀ V₀ D₀ G₀ S₀ W₀ U₀ J₀ K₀ X₀ Y₀ L₀ H₀ N₀ E₀ : M.Domain}
def Supplies (M : Structure.{u}) (ψ₀ : BinarySchema 1) (w c : M.Domain) : Prop :=
  ∀ {K₁ : Structure.{u}} (C₁ : K₁.Models ZFC) (e : M.Domain → K₁.Domain),
    Function.Injective e → (∀ a y, K₁.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) →
    K₁.IsOmega (e w) → ∀ ξ θ S a, K₁.IsInfiniteCardinal (pairing C₁) (e w) ξ →
      K₁.MemberSubset ξ θ → BaireRows_d (pairing C₁) (e w) ξ S →
      Matrix.Triple_d K₁ a (e c) ξ S → Small.Candidate_d (pairing C₁) ψ₀ (e w) θ a

theoremₛ dom_supply : Supplies M Restricted.hechler w w := by
  intro K₁ C₁ e _ _ nat ξ θ S a
  exact Restricted.hechler_candidate C₁ nat

theoremₛ loc_supply : Supplies M Restricted.localization w w := by
  intro K₁ C₁ e _ _ nat ξ θ S a
  exact Restricted.loc_candidate C₁ nat

theoremₛ rand_supply (hw : M.IsOmega w) (alpha : RandomCode.Alphabet_d pairs w c) :
    Supplies M Random.request w c := by
  intro K₁ C₁ e inj full nat ξ θ S a
  exact Random.candidate C₁ nat (RandomCode.image_alphabet Z C₁ e inj full hw nat alpha)

theoremₛ input {ψ₀ : BinarySchema 1} (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M i D V b) (hw : M.IsOmega w) (cc : Ccc_d M pairs w D V D)
    (inf : M.IsInfiniteCardinal pairs w ξ) (le : M.MemberSubset ξ θ)
    (ck : Check_d M b w k) (cl : Check_d M b ξ l) (cm : Check_d M b θ m)
    (cz : Check_d M b c z) (nr : Name_d M D r) (supply : Supplies M ψ₀ w c) :
    ∃ d a, Stock_d M D V k l r d ∧ Tag_d M D z l d a ∧ Small.Input_d M ψ₀ D V k m a := by
  have name {v s} (c : Check_d M b v s) := check_name_l M (check_range_l M zf) row.base c
  obtain_dep ⟨d,st⟩ := stock Z enum onto row ck cl nr
  obtain_dep ⟨a,na,code⟩ := tag Z (name cz) (name cl) st.2.1
  refine ⟨d,a,st,code,na,fun p hp ne => ?_⟩
  let η₀ : Env M 3 := ⟨Surface.sp_cons a (Surface.sp_cons m
    (Surface.sp_cons k Fin.elim0)),fun _ => D⟩
  apply forces_countable_l row.order zf enum onto
    (Small.candidate_m ψ₀ (.bound 2) (.bound 1) .newest)
    (Small.candidate_m_freeClosed ψ₀ _ _ _ rfl rfl rfl) η₀
    (Fin.cases na (Fin.cases (name cm) (Fin.cases (name ck) (fun j => Fin.elim0 j)))) hp ne
  intro Ω gen _ η val
  have gb := at_top row.order row.base row.top gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l row.order zf gen gb
  have ez := preserves_zfc_l row.order Z gen
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  obtain_dep ⟨x₀,vr⟩ := name_value_l (R := V) (z := D) (U := Ω) nr
  obtain_dep ⟨d₀,vd⟩ := name_value_l (R := V) (z := D) (U := Ω) st.2.1
  have ok := read Z ck cl row.order gen gb e chk ez st vr vd
  have key' := tag_value Z row.order gen code (chk _ _ cz) (chk _ _ cl) vd (val 0)
  apply (Small.candidate_sat_l (pairing ez) ψ₀ ez.1 η (.bound 2) (.bound 1) .newest).mpr
  change Small.Candidate_d (pairing ez) ψ₀ (η.bound 2) (η.bound 1) (η.bound 0)
  have ew : η.bound 2 = e w := qval_unique_l (val 2) (chk _ _ ck)
  have em : η.bound 1 = e θ := qval_unique_l (val 1) (chk _ _ cm)
  rw [ew,em]
  refine supply ez e inj full nat _ _ _ _
    (ccc_infinite_cardinal_l row.order Z gen hw cc inf gb e inj full chk) ?_ ok.1 key'
  intro y hy
  obtain ⟨v,hv,rfl⟩ := (full ξ y).mp hy
  exact (full θ _).mpr ⟨v,le v hv,rfl⟩

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
