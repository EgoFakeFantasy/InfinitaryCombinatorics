import SubmatrixTrace
import YesMetaZFC.Model.SetTheory.ProjectBounded

/-! Testing small forcing statements through the projected generics of a complete extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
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
/-- Absolute for full membership embeddings between arbitrary
models of ZFC. This includes the upstream bounded fragment. -/
def Absolute {n} (φ : Formula 1 n) : Prop :=
  ∀ {L K : Structure.{u}}, L.Models ZFC → K.Models ZFC →
    ∀ j : L.Domain → K.Domain, Function.Injective j →
      (∀ a y, K.mem y (j a) ↔ ∃ x, L.mem x a ∧ j x = y) →
      ∀ ρ : Env L n, Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l j ρ) φ

theoremₛ bounded {n} {φ : Formula 1 n} (h : φ.IsDelta0) : Absolute.{u} φ :=
  fun _ _ j inj full => delta0_image_l j inj full h

variable {n : Nat} {φ : Formula 1 n} {ρ : Env M n}
variable (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (O : order B R B) (big : order D V D) (sub : Complete_d M B R D V)
include enum surj O big sub

/-- To test a statement in the smaller forcing it suffices to
use restrictions of large generics. The density argument only
needs one large generic through each smaller condition. -/
theoremₛ test_suborder (fc : φ.FreeClosed)
    (names : ∀ t : Term n, Name_d M B (t.eval ρ)) (hp : M.mem p B)
    (read : ∀ H, Generic_d M D V D H → H p →
      ∀ η : Env (extension_l M zf B R B (fun a => M.mem a B ∧ H a)) n,
      (∀ i, Qval_d M B R B (fun a => M.mem a B ∧ H a) (ρ.bound i) (η.bound i)) →
      Formula.satisfies η φ) :
    Forces_d M B R B φ ρ p := by
  have reg := forces_regular_l O zf φ ρ names
  apply reg.2 p hp (nz Z hp)
  intro q qp
  have qd := sub.1 q qp.1
  obtain_dep ⟨H,g,gq⟩ := internal_generic_l big enum surj qd (nz Z qd)
  obtain_dep ⟨j,inc⟩ := model Z O big sub g
  have gp := inc.generic.upward q p ⟨qp.1,gq⟩ hp qp.2.2
  let G := fun a => M.mem a B ∧ H a
  have each i := name_value_l (R := R) (z := B) (U := G) (names (.bound i))
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice each
  obtain_dep ⟨d,_⟩ := name_value_l (R := R) (z := B) (U := G) (names (.free 0))
  let η : Env (extension_l M zf B R B G) n := ⟨v,fun _ => d⟩
  obtain_dep ⟨a,ga,yes⟩ := (forcing_closed_truth_l zf O inc.generic φ fc ρ η hv).mpr
    (read H g gp.2 η hv)
  obtain_dep ⟨r,gr,rq,ra⟩ := inc.generic.directed q a ⟨qp.1,gq⟩ ga
  have hr := gr.1
  exact ⟨r,⟨hr,nz Z hr,rq⟩,reg.1 a r ga.1 ⟨hr,nz Z hr,ra⟩ yes⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
