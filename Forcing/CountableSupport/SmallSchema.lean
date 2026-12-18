import SmallReading

/-! The formula for a projected factor, with six parameters followed by the order relation. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Small
open Eventual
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
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
noncomputable def requirement (ψ₀ : BinarySchema 1) : UnarySchema 6 := {
  code := closedₛ[solution_m_freeClosed ψ₀ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl]
    solution_m ψ₀ (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }

theoremₛ requirement_iff (ψ₀ : BinarySchema 1) (ξ₀ : Env M 6) (q : M.Domain) :
    (requirement ψ₀).denote ξ₀ q ↔ Solution_d pairs ψ₀ (ξ₀.bound 5) (ξ₀.bound 4)
      (ξ₀.bound 3) (ξ₀.bound 2) (ξ₀.bound 1) (ξ₀.bound 0) q := by
  simp only [requirement,schema_eval,solution_sat_l pairs ψ₀ Z.1]
  exact Iff.rfl

include Z in
theoremₛ force_solution (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {ψ₀ : BinarySchema 1} (row : Row_stage_d M i D V b)
    (nk : Name_d M D k) (nm : Name_d M D m) (nr : Name_d M D R) (nt : Name_d M D t)
    (ny : Name_d M D y) (na : Name_d M D a) (nn : Name_d M D N)
    (top' : Forces_d M D V D (requirement ψ₀).code.erase
      ((((((((Definable.nilEnv a).push k).push m).push R).push t).push y).push a).push N) b) :
    Stage_d M ψ₀ D V k m R t y a N := by
  refine ⟨nn,?_⟩
  intro p hp ne
  let η : Env M 7 := ⟨Surface.sp_cons N (Surface.sp_cons a (Surface.sp_cons y
    (Surface.sp_cons t (Surface.sp_cons R (Surface.sp_cons m
    (Surface.sp_cons k Fin.elim0)))))),fun _ => D⟩
  apply forces_countable_l row.order zf enum onto
    (solution_m ψ₀ (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (solution_m_freeClosed ψ₀ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl) η
    (Fin.cases nn (Fin.cases na (Fin.cases ny
    (Fin.cases nt (Fin.cases nr (Fin.cases nm
    (Fin.cases nk (fun j => Fin.elim0 j)))))))) hp ne
  intro Ω gen gp ξ val
  have gb := gen.upward p b gp row.base (row.top p hp)
  have ez := preserves_zfc_l row.order Z gen
  let τ : Env (large) 6 := ⟨fun j => ξ.bound j.succ,ξ.free⟩
  let ρ₀ := ((((((Definable.nilEnv a).push k).push m).push R).push t).push y).push a
  have vals : ∀ j, Qval_d M D V D Ω ((ρ₀.push N).bound j) ((τ.push (ξ.bound 0)).bound j) :=
    Fin.cases (val 0) (Fin.cases (val 1) (Fin.cases (val 2)
      (Fin.cases (val 3) (Fin.cases (val 4) (Fin.cases (val 5)
      (Fin.cases (val 6) (fun j => Fin.elim0 j)))))))
  have sat := (forcing_closed_truth_l zf row.order gen (requirement ψ₀).code.erase
    (requirement ψ₀).code.closed (ρ₀.push N) (τ.push (ξ.bound 0)) vals).mp ⟨b,gb,top'⟩
  have ok := (requirement_iff ez ψ₀ τ (ξ.bound 0)).mp
    ((UnarySchema.denote_iff (requirement ψ₀) τ (ξ.bound 0)).mpr sat)
  exact (solution_sat_l (pairing ez) ψ₀ ez.1 ξ
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mpr ok


end Guardrail.Small
end InfinitaryCombinatorics.CountableSupport
