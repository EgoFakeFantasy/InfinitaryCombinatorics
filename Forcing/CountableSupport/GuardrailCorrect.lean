import GuardrailAdvance

/-! Return from all prefix extensions to a definable ground test for the factor. -/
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

set_predicate Works_d / works_m (w X L T R S P G Q) in M using I₀ :=
  ⟪∃ U, Charged_d(w,X,L,T,G,U) ∧ Coordinate_d(w,X,R,S,P,Q,U)⟫

/-- Ground test used by the recursion. The first part realizes
arbitrary trials above a prefix. The second part keeps a common
trial while also extending a prescribed last label. -/
set_predicate Correct_d / correct_m (w D V b W X L T R S P) in M using I₀ :=
  ⟪∀ A, A ⊆ X → finite_sat_l(w,A) → ∀ p ∈ D,
    (∀ k ∈ w, Slide_d(D,V,b,W,P,S,A,k,p)) ∧
    ∀ x ∈ P, (∀ y ∈ A, entry_sat_l(y,p,L) ∧
      ∀ z ∈ P, entry_sat_l(y,z,R) → Press_d(D,V,b,W,p,x,z)) →
      ∀ n ∈ w, Advance_d(w,D,V,b,W,P,T,S,A,n,p,x)⟫
end

theoremₛ correct (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (hw : M.IsOmega w) (O : order D V D) (hb : M.mem b D)
    (top : ∀ p, M.mem p D → ent p b V) (nw : Name_d M D W)
    (single : Single_d M w X P S) (dt : Persistent_d M D V T)
    (works : ∀ H, Generic_d M D V D H →
      let K := extension_l M zf D V D H
      ∀ (e : M.Domain → K.Domain),
        (∀ v u, Check_d M b v u → Qval_d M D V D H u (e v)) →
        (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) → Function.Injective e →
        ∀ (ez : K.Models ZFC) (G Q : K.Domain), (∀ x, x ∈ G ↔ ∃ p, H p ∧ e p = x) →
          Qval_d M D V D H W Q →
          Works_d (pairing ez) (e w) (e X) (e L) (e T) (e R) (e S) (e P) G Q) :
    Correct_d pairs w D V b W X L T R S P := by
  intro A ax fa p hp
  obtain_dep ⟨H,gen,gp⟩ := internal_generic_l O enum surj hp (nz Z hp)
  have ez := preserves_zfc_l O Z gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen (gen.upward p b gp hb (top p hp))
  obtain_dep ⟨τ,name⟩ := gname_exists_l zf hb
  obtain_dep ⟨G,vg⟩ := name_value_l (R := V) (z := D) (U := H) name.1
  have read := gname_value_l zf O gen name vg e chk
  obtain_dep ⟨Q,vq⟩ := name_value_l (R := V) (z := D) (U := H) nw
  have nat := image_omega_l (hEN := ez.1) e inj full zf
    (internal_foundation_l O zf gen) hw
    (fun Y => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) Y (e w))
  obtain_dep ⟨U,charged,coord⟩ := works H gen e chk full inj ez G Q read vq
  refine ⟨fun _ hk => from_prefix Z O gen e chk inj full read vq ez nat hb nw
    single ax fa coord gp hk,?_⟩
  intro x hx active n hn
  exact from_limit Z O gen e chk inj full read vq ez nat hb nw single ax fa
    coord charged dt gp hx active hn

end Guardrail
end InfinitaryCombinatorics.CountableSupport
