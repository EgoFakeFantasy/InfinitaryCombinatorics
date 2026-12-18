import ConeReductionLaw
import RandomComparison
import CantorCross

/-! Absolute tests on the graph codes used in the four systems. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B D E F G H I J L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "prod" => M.IsCartesianProduct pairs
include Z in
theoremₛ omega_eq (h : M.IsOmega v) (k : M.IsOmega w) : v = w :=
  Z.1.eq_of_same_members v w fun i => ⟨h.2 w k.1 i,k.2 v h.1 i⟩

variable {K : Structure.{u}} (C : K.Models ZFC)
    (e : M.Domain → K.Domain) (inj : Function.Injective e)
    (full : ∀ a y, K.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include Z C inj full

/-- Reflect validity of a function code. The source model need
not have a standard ω, and the code might be malformed. -/
theoremₛ function_iff : K.IsSetFunctionFromTo (pairing C) (e f) (e A) (e B) ↔ func f A B := by
  refine ⟨?_,image_function_l e inj full⟩
  intro F
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) C.1
  have mem {a b} : K.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  have total i (hi : M.mem i A) : ∃ x, M.mem x B ∧ ent i x f := by
    obtain_dep ⟨y,hy,iy⟩ := F.2.2 (e i) (mem.mpr hi)
    obtain ⟨x,hx,rfl⟩ := (full B y).mp hy
    exact ⟨x,hx,(edge _ _ _).mpr iy⟩
  refine ⟨⟨?_,?_⟩,?_,total⟩
  · intro t ht
    obtain_dep ⟨a,b,p⟩ := F.1.1 (e t) (mem.mpr ht)
    obtain_dep ⟨x,y,h,_⟩ := image_kpair_pull_l kp C.1 e inj full p
    exact ⟨x,y,h⟩
  · exact fun i x y ix iy => inj (F.1.2 _ _ _ ((edge _ _ _).mp ix) ((edge _ _ _).mp iy))
  intro i
  exact ⟨fun h => (total i h).elim fun x g => ⟨x,g.2⟩,
    fun ⟨x,h⟩ => mem.mp (F.input_mem_of_pairMember ((edge _ _ _).mp h))⟩

theoremₛ injection_iff : K.IsSetInjectionFromTo (pairing C) (e f) (e A) (e B) ↔
    M.IsSetInjectionFromTo pairs f A B := by
  refine ⟨?_,image_injection_l e inj full⟩
  intro h
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) C.1
  exact ⟨(function_iff Z C e inj full).mp h.1,fun i j x a b =>
    inj (h.2 _ _ _ ((edge _ _ _).mp a) ((edge _ _ _).mp b))⟩

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
