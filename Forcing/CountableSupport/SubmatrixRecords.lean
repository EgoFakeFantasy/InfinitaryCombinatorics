import SubmatrixRow

/-! A name for the cone determines a ground list of nice names. -/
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
variable (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (O : order D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
include enum surj O hb top

/-- The old function f lists a nice name at every index. It
simultaneously agrees with the chosen cone in all extensions. -/
theoremₛ record_all (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (cc : Ccc_d M pairs ν D V D) (sl : card L ν) (q : Pool_d pairs ν b D L Q)
    {ψ : BinarySchema 1} (nt : Name_d M D t) (sol : Witness Z ψ b D V c N L S E t) :
    ∃ f, func f S Q ∧ ∀ i s, ent i s f → Recorded_d M b D V t i s := by
  let ρ := ((((Definable.nilEnv b).push b).push D).push V).push t
  let φ : BinarySchema 4 := {
    code := closedₛ recorded_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i s : φ.denote ρ i s ↔ Recorded_d M b D V t i s :=
    readₛ recorded_sat_l M Z.1 ((ρ.push i).push s)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,ff,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := S) (Y := Q) (by
    intro i hi
    obtain_dep ⟨s,hs,ok⟩ := record_row Z enum surj O hb top hw inf cc sl nt sol hi
    exact ⟨s,(q s).mpr hs,(rel i s).mpr ok⟩)
  exact ⟨f,ff,fun i s entry => (rel i s).mp (pick i s entry)⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
