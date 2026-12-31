import SubmatrixFix
import SubmatrixRecords

/-! Recovering a ground cone from all generic extensions. -/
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

/-- Converse to realization. The cutoff is first chosen in
each extension. The chain and directedness hypotheses turn it
into a single ground cutoff for all generics. -/
theoremₛ extract (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (cc : Ccc_d M pairs ν D V D) (sl : card L ν)
    (k : ord κ) (lt : M.mem ν κ) (pre : Preord_d M S E) (dir : Cones.Directed_d pairs S E κ)
    (p : Pool_d pairs ν b D N P) (q : Pool_d pairs ν b D L Q)
    {ψ : BinarySchema 1} (code : Test_d M ψ D V a P Q T)
    (ca : Check_d M b c a) (all : InAll Z ψ b D V c N L S E) :
    Cones.COB_d pairs P Q T S E := by
  obtain_dep ⟨t,nt,sol⟩ := solution_name Z enum surj O hb top all
  obtain_dep ⟨f,fn,records⟩ := record_all Z enum surj O hb top hw inf cc sl q nt sol
  have chain : ChainAt_d pairs κ D V := fun A ant => ⟨ν,lt,cc A ant⟩
  refine ⟨f,fn,fun x hx => ?_⟩
  obtain_dep ⟨i,hi,yes⟩ := fix_cutoff Z enum surj O hb top k chain pre dir nt sol ca
    ((p x).mp hx).1
  exact ⟨i,hi,fun j hj ij s hs js => (code x hx s hs).mpr
    (yes j hj ij s (simple_name Z hb ((q s).mp hs).1) (records j s js))⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
