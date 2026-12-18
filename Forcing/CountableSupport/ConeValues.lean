import ConeReadout

/-! Read the two target cardinals in any generic extension. -/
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
theoremₛ target_size (t : Target_d pairs w κ) :
    M.IsInfiniteCardinal pairs w κ :=
  ⟨t.1.1,ZF.exists_inclusionInjection zf pairs (t.1.1.1.transitive.memberSubset t.2)⟩

variable (O : order D V D) (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include O gen chk full inj
variable (C₀ : (large).Models ZFC)
include C₀
local_alias "op" => kpair_interpretation_l (large) (And.left C₀)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C₀)))


/-- ccc preserves the directedness needed for all three estimates.
The witnesses and competing families in the calculation range
over the extension, including new families of old objects. -/
theoremₛ read_evidence {ψ : BinarySchema 1} (hw : M.IsOmega w)
    (cc : Ccc_d M pairs w D V D) (gb : Ω b) (top : ∀ p, M.mem p D → ent p b V)
    (low : Target_d pairs w κ) (high : Target_d pairs w ρ)
    (h : Evidence_d pairs ψ D V b c N L κ ρ) :
    Values_d (op) ψ (e c) (e N) (e L) (e κ) (e ρ) := by
  obtain_dep ⟨X,E,Y,Q,U,R,a,g,t,m,n,l⟩ := h
  have hb := (gen.proper b gb).1
  have cb := ccc_infinite_cardinal_l O Z gen hw cc (target_size Z low) gb e inj full chk
  have cd := ccc_infinite_cardinal_l O Z gen hw cc (target_size Z high) gb e inj full chk
  have left := Cones.index_lift Z O gen e inj full chk C₀ gb hw low.1.1.1
    (omega_size Z hw) low.2 cc a
  have right := Cones.index_lift Z O gen e inj full chk C₀ gb hw high.1.1.1
    (omega_size Z hw) high.2 cc g
  have last := Cones.index_lift Z O gen e inj full chk C₀ gb hw low.1.1.1
    (omega_size Z hw) low.2 cc t
  exact read_numbers C₀ cb.1 cd.1 left right last
    (read_on Z ψ O hb top m Ω gen e chk full inj C₀)
    (read_on Z (opposite ψ) O hb top n Ω gen e chk full inj C₀)
    (read_on Z (opposite ψ) O hb top l Ω gen e chk full inj C₀)

end Submatrix
end InfinitaryCombinatorics.CountableSupport
