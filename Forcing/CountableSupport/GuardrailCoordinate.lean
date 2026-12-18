import GuardrailPress

/-! Root limits and simultaneous tail extension at one coordinate. -/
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
variable (M : Structure.{u})

/-- At the current coordinate R(y) is the requested limit label,
if any. S(y,k) is the label to realize on trial k. -/
set_predicate Roots_d / roots_m (P Q R A x) in M :=
  ⟪∀ y ∈ A, ∀ z ∈ P, entry_sat_l(y,z,R) → entry_sat_l(x,z,Q)⟫

set_predicate Trials_d / trials_m (P Q S A k x) in M :=
  ⟪∀ y ∈ A, ∀ z ∈ P, Bounding.mark_sat_l(S,y,k,z) → entry_sat_l(x,z,Q)⟫
end

variable (I₀ : kpair_convention_l.Interpretation M) in
/-- The first clause handles tails beyond a bounded support.
The second is the finite simultaneous ultrafilter limit condition. -/
set_predicate Coordinate_d / coordinate_m (w X R S P Q U) in M using I₀ :=
  ⟪∀ A, A ⊆ X → finite_sat_l(w,A) →
    (∀ k ∈ w, ∃ z ∈ P, Trials_d(P,Q,S,A,k,z)) ∧
    ∀ x ∈ P, Roots_d(P,Q,R,A,x) → ∃ B ∈ U, ∀ k ∈ B,
      ∃ z ∈ P, entry_sat_l(z,x,Q) ∧ Trials_d(P,Q,S,A,k,z)⟫

variable (O : order D V D) (gen : Generic_d M D V D Ω)
    (e₀ : M.Domain → (large).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e₀ a))
    (inj : Function.Injective e₀)
    (full : ∀ a y, y ∈ e₀ a ↔ ∃ x, M.mem x a ∧ e₀ x = y)
    {G₀ Q₀ : (large).Domain} (read : ∀ x, x ∈ G₀ ↔ ∃ p, Ω p ∧ e₀ p = x)
    (vq : Qval_d M D V D Ω W Q₀)
    (ez : (large).Models ZFC) (nat : (large).IsOmega (e₀ w))
include O gen chk inj full vq
theoremₛ roots (hb : M.mem b D) (gp : Ω p)
    (active : ∀ y, M.mem y A → ∀ z, M.mem z P → ent y z R → Press_d M D V b W p x z) :
    Roots_d (large) (e₀ P) Q₀ (e₀ R) (e₀ A) (e₀ x) := by
  intro j hj v hv jv
  obtain ⟨y,hy,rfl⟩ := (full A j).mp hj
  obtain ⟨z,hz,rfl⟩ := (full P v).mp hv
  exact (press_iff Z O hb gen e₀ chk vq).mpr ⟨p,gp,active y hy z hz
    ((image_entry_iff_l e₀ inj full (KP.exists_pair kp) (preserves_zfc_l O Z gen).1 y z R).mpr jv)⟩

include read ez nat

theoremₛ trials (hb : M.mem b D) (nw : Name_d M D W)
    (single : Single_d M w X P S) (ax : M.MemberSubset A X) (fa : fin w A)
    (hk : M.mem k w)
    (hit : Trials_d (large) (e₀ P) Q₀ (e₀ S) (e₀ A) (e₀ k) (e₀ x)) :
    ∃ r, Ω r ∧ ∀ y, M.mem y A → Accepts_d M D V b W P S k x y r := by
  apply press_all Z O gen e₀ chk inj full read vq ez nat hb nw single ax fa hk
  intro y hy z hz mark
  exact hit (e₀ y) ((image_member_l e₀ inj full).mpr hy)
    (e₀ z) ((image_member_l e₀ inj full).mpr hz) ((image_mark Z ez e₀ inj full).mpr mark)

end Guardrail
end InfinitaryCombinatorics.CountableSupport
