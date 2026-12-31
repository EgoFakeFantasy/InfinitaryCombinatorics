import ConeSystems
import SubmatrixTest

/-! Read a definable relation in the extension on the full new power sets. -/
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
section
variable (M : Structure.{u}) (ψ : BinarySchema 1)
set_predicate FormulaAt_d / formulaAt_m (a x y) in M using ψ :=
  ⟪binary_pred_anchor_l (rowₛ[a],x,y,a)⟫

set_predicate Represents_d / represents_m (a X Y T) in M using ψ :=
  ⟪∀ x ∈ X, ∀ y ∈ Y, entry_sat_l(x,y,T) ↔ FormulaAt_d(a,x,y)⟫
end

variable (I : kpair_convention_l.Interpretation M) (ψ : BinarySchema 1) in
set_predicate RealCone_d / realCone_m (a N L S E) in M using I, ψ :=
  ⟪∃ X Y T, Formula.satisfies_isPowerSet_iff(X,N) ∧
    Formula.satisfies_isPowerSet_iff(Y,L) ∧ Represents_d(a,X,Y,T) ∧ Cones.cob_sat_l(X,Y,T,S,E)⟫

include Z in
theoremₛ graph (ψ : BinarySchema 1) (a X Y : M.Domain) :
    ∃ T, Represents_d M ψ a X Y T := by
  obtainₛ W,un := ⟪X ∪ Y⟫
  obtainₛ T,_rel,law := ⟪x, y ∈ W | FormulaAt_d[ψ] (a,x,y)⟫ using pairs
  exact ⟨T,fun x hx y hy => (law x y).trans
    ⟨fun h => h.2.2,fun h => ⟨(un x).mpr (.inl hx),(un y).mpr (.inr hy),h⟩⟩⟩

/-- Reading the predicate on the actual two outputs only
uses the truth lemma. No absoluteness is needed at this step. -/
theoremₛ holds (O : order D V D) (gen : Generic_d M D V D Ω)
    {ψ : BinarySchema 1} (yes : Forced_d M ψ D V a x y)
    {c u v : (large).Domain} (va : Qval_d M D V D Ω a c)
    (vx : Qval_d M D V D Ω x u) (vy : Qval_d M D V D Ω y v) :
    FormulaAt_d (large) ψ c u v := by
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  let η : Env (large) 1 := ⟨Surface.sp_cons c Fin.elim0,fun _ => c⟩
  apply (BinarySchema.denote_iff ψ η u v).mpr
  exact (forcing_closed_truth_l zf O gen ψ.code.erase ψ.code.closed (env a x y a)
    ((η.push u).push v) (Fin.cases vy (Fin.cases vx (Fin.cases va (fun i => Fin.elim0 i))))).mp
    ⟨p,gp,(read_forced Z).mp yes p (gen.proper p gp).1⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
