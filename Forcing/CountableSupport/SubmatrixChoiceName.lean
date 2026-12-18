import SubmatrixSentence

/-! Use the maximum principle over arbitrary partial orders with top. -/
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
theoremₛ at_top (O : order D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (gen : Generic_d M D V D Ω) : Ω b := by
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  exact gen.upward p b gp hb (top p (gen.proper p gp).1)

variable (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (O : order D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
include enum surj O hb top

include Z in
/-- One name for a witness in all generics, with the
parameter values supplied by the caller. -/
theoremₛ select {m : Nat} (φ : UnarySchema m) (ρ : Env M m)
    (names : ∀ i, Name_d M D (ρ.bound i))
    (solve : ∀ H, Generic_d M D V D H →
      ∀ ξ : Env (extension_l M zf D V D H) m,
        (∀ i, Qval_d M D V D H (ρ.bound i) (ξ.bound i)) → ∃ y, φ.denote ξ y) :
    ∃ t, Name_d M D t ∧ ∀ H, Generic_d M D V D H →
      ∀ ξ : Env (extension_l M zf D V D H) m,
        (∀ i, Qval_d M D V D H (ρ.bound i) (ξ.bound i)) →
        ∀ y, Qval_d M D V D H t y → φ.denote ξ y := by
  obtain_dep ⟨t,nt,_,pick⟩ := maximum_l O Z φ ρ names
  have force : Forces_d M D V D φ.code.erase (ρ.push t) b := by
    apply (pick b hb (nz Z hb)).mp
    apply forces_countable_l O zf enum surj (.existsE φ.code.erase) φ.code.closed
      ρ names hb (nz Z hb)
    intro H gen _ ξ val
    obtain_dep ⟨y,good⟩ := solve H gen ξ val
    exact (Formula.satisfies_exists_iff _ _).mpr ⟨y,(UnarySchema.denote_iff φ ξ y).mp good⟩
  refine ⟨t,nt,fun H gen ξ val y vy => (UnarySchema.denote_iff φ ξ y).mpr ?_⟩
  exact (forcing_closed_truth_l zf O gen φ.code.erase φ.code.closed
    (ρ.push t) (ξ.push y) (Fin.cases vy val)).mp ⟨b,at_top O hb top gen,force⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
