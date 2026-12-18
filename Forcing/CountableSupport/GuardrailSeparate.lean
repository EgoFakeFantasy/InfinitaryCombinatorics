import GuardrailSize

/-! Point separation for the Engelking–Karłowicz family of guardrails. -/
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
variable (M : Structure.{u}) in
set_predicate Split_d / split_m (p z) in M :=
  ⟪∀ A B, kpair_sat_l(p,A,B) → ¬ Formula.satisfies_extensionalEq_iff_eq(A,B) → ¬ (z ∈ A ↔ z ∈ B)⟫

/-- A ν-sized family of subsets can be separated by at most ν
points. The diagonal pairs may be sent to any point of μ. -/
theoremₛ separate (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (ne : M.mem o μ) (sz : card U ν)
    (inside : ∀ A, M.mem A U → M.MemberSubset A μ) :
    ∃ D, M.MemberSubset D μ ∧ card D ν ∧
      ∀ A, M.mem A U → ∀ B, M.mem B U → (∀ z, M.mem z D → (M.mem z A ↔ M.mem z B)) → A = B := by
  obtainₛ W,rect := ⟪U × U⟫ using pairs
  have size := ZF.infinite_product_l pairs zf hw inf sz sz rect
  let ρ := Definable.nilEnv U
  let φ : BinarySchema 0 := {code := closedₛ split_m (.bound 1) .newest}
  have rel p z : φ.denote ρ p z ↔ Split_d M p z :=
    readₛ split_sat_l M Z.1 ((ρ.push p).push z) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := W) (Y := μ) (by
    intro p hp
    obtain_dep ⟨A,ha,B,hb,key⟩ := (rect p).mp hp
    by_cases eq : A = B
    · subst B
      refine ⟨o,ne,(rel p o).mpr fun a b tag diff => ?_⟩
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
      exact (diff rfl).elim
    have diff : ∃ z, M.mem z μ ∧ ¬ (M.mem z A ↔ M.mem z B) := by
      apply Classical.byContradiction
      intro no
      exact eq (Z.1.eq_of_same_members A B fun z => ⟨fun h => Classical.byContradiction
        fun k => no ⟨z,inside A ha z h,fun iff' => k (iff'.mp h)⟩,
        fun h => Classical.byContradiction fun k => no ⟨z,inside B hb z h,fun iff' => k (iff'.mpr h)⟩⟩)
    obtain_dep ⟨z,hz,h⟩ := diff
    refine ⟨z,hz,(rel p z).mpr fun a b tag _ => ?_⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
    exact h)
  obtainₛ D,ran := ⟪ranₛ(f)⟫
  refine ⟨D,?_,small_range Z inf.1.1 size fn.1 fn.2.1 ran,?_⟩
  · intro z hz
    obtain_dep ⟨_,pz⟩ := (ran z).mp hz
    exact fn.output_mem_of_pairMember pz
  intro A ha B hb agree
  obtain_dep ⟨p,key⟩ := (pairs).total A B
  obtain_dep ⟨z,_,pz⟩ := fn.2.2 p ((rect p).mpr ⟨A,ha,B,hb,key⟩)
  exact Classical.byContradiction fun diff =>
    (rel p z).mp (law p z pz) A B key diff (agree z ((ran z).mpr ⟨p,pz⟩))

end Guardrail
end InfinitaryCombinatorics.CountableSupport
