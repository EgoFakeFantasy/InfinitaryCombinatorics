import GuardrailProject
import GuardrailCorrect

/-! Finite simultaneous realization on a row and its table formulation. -/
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
variable (M : Structure.{u}) in
set_predicate Realized_d / realized_m (α b t P D V J A k p) in M :=
  ⟪∀ y ∈ A, ∀ a, kpair_sat_l(a,y,k) → Covers_d(α,b,t,P,D,V,J,a,p)⟫

section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate Fair_d / fair_m (w α b t P D V X K J) in M using I₀ :=
  ⟪∀ A, A ⊆ X → finite_sat_l(w,A) → ∀ p ∈ D,
    (∀ y ∈ A, Covers_d(α,b,t,P,D,V,K,y,p)) →
    ∀ n ∈ w, ∃ k ∈ w, n ∈ k ∧ ∃ q ∈ D, entry_sat_l(q,p,V) ∧
      Realized_d(α,b,t,P,D,V,J,A,k,q)⟫

set_predicate Good_d / good_m (w i b t P D V X K J W) in M using I₀ :=
  ⟪∃ R S I L T, Section_d(K,i,R) ∧ Section_d(J,i,S) ∧
    Formula.satisfies_isCartesianProduct_iff(I,X,w) ∧
    Stamp_d(i,b,t,P,D,V,K,X,L) ∧ Stamp_d(i,b,t,P,D,V,J,I,T) ∧
    Correct_d(w,D,V,b,W,X,L,T,R,S,P)⟫
end

theoremₛ realize_down (O : order D V D) (hp : M.mem p D) (hq : M.mem q D) (qp : ent q p V)
    (h : Realized_d M α b t P D V J A k p) : Realized_d M α b t P D V J A k q :=
  fun y hy a tag => cover_down O hp hq qp (h y hy a tag)

theoremₛ requests_iff (O : order D V D) (pi' : prod I X w)
    (left : Stamp_d M i b t P D V K X L) (right : Stamp_d M i b t P D V J I T) :
    Requests_d pairs w D V X L T ↔ Fair_d pairs w i b t P D V X K J := by
  constructor
  · intro req A ax fa p hp active n hn
    obtain_dep ⟨q,hq,qp,k,hk,nk,hits⟩ := req.2.2 A ax fa p hp
      (fun y hy => (left y p).mpr ⟨ax y hy,hp,active y hy⟩) n hn
    exact ⟨k,hk,nk,q,hq,qp,fun y hy a tag =>
      (read_trial Z pi' right (ax y hy) hk hq tag).mp (hits y hy)⟩
  intro fair
  refine ⟨persistent O left,persistent O right,?_⟩
  intro A ax fa p hp active n hn
  obtain_dep ⟨k,hk,nk,q,hq,qp,hits⟩ := fair A ax fa p hp
    (fun y hy => ((left _ _).mp (active y hy)).2.2) n hn
  refine ⟨q,hq,qp,k,hk,nk,fun y hy => ?_⟩
  obtain_dep ⟨a,tag⟩ := (pairs).total y k
  exact (read_trial Z pi' right (ax y hy) hk hq tag).mpr (hits y hy a tag)

theoremₛ Extension.realize (ext : Extension pairs i j b t P D V B R W)
    (sect : Section_d M J i S) (hr : M.mem r D)
    (hz : M.mem z P) (slot' : Matrix.Slot_d M i b t r z u)
    (h : Realized_d M i b t P D V J A k r)
    (accepted : ∀ y, M.mem y A → Accepts_d M D V b W P S k z y r) :
    Realized_d M j b t P B R J A k u :=
  fun y hy a tag => (ext.cover Z sect hr hz slot').mpr
    ⟨h y hy a tag,fun x hx ax => accepted y hy x hx ⟨a,tag,ax⟩⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
