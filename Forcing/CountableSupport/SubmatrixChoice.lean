import SubmatrixRules
import MatrixTail
import SuborderClosure

/-! Build a fixed operation for a definable family of small-set requests. -/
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
/-- Restrict to the solvable instances, then choose just one
output for each small set of parameters. The operation is fixed
before any of the traces are formed. -/
theoremₛ selector (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (P : M.Domain) {n} (φ : BinarySchema n) (ρ : Env M n)
    {R : M.Domain → M.Domain → Prop} (read : ∀ x y, φ.denote ρ x y ↔ R x y) :
    ∃ F, Rule_d pairs ν F ∧ ∀ H, Stable_d pairs ν F H →
      ∀ A, M.mem A P → M.MemberSubset A H → card A ν →
        (∃ y, R A y) → ∃ y, M.mem y H ∧ R A y := by
  let ψ : UnarySchema n := {code := closedₛ[φ.code.closed] .existsE φ.code.erase}
  have rel A : ψ.denote ρ A ↔ ∃ y, R A y :=
    (show ψ.denote ρ A ↔ ∃ y, φ.denote ρ A y by
      simp only [ψ,schema_eval,Formula.satisfies_exists_iff]).trans (exists_congr (read A))
  obtain_dep ⟨T,cut⟩ := ZF.separation_exists_d zf ψ ρ P
  obtain_dep ⟨_,F,fn,law⟩ := ZFC.collect_choice_l pairs Z φ ρ T (by
    intro A ha
    obtain_dep ⟨y,h⟩ := (rel A).mp ((cut A).mp ha).2
    exact ⟨y,(read A y).mpr h⟩)
  refine ⟨F,functional Z hw inf fn.1,fun H stable A ha sub sm ok => ?_⟩
  obtain_dep ⟨y,_,ay⟩ := fn.2.2 A ((cut A).mpr ⟨ha,(rel A).mpr ok⟩)
  exact ⟨y,stable A sub sm y ay,(read A y).mp (law A y ay)⟩

/- Encode a common lower bound request by the set of its
arguments. This operation is also useful beyond pairs. -/
section
variable (M : Structure.{u})
set_predicate Lower_d / lower_m (D V A x) in M :=
  ⟪x ∈ D ∧ ∀ p ∈ A, entry_sat_l(x,p,V)⟫

set_predicate Away_d / away_m (D V A x) in M :=
  ⟪x ∈ D ∧ Misses_d(D,V,A,x)⟫
end

theoremₛ lower_rule (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (D V : M.Domain) :
    ∃ F, Rule_d pairs ν F ∧ ∀ H, Stable_d pairs ν F H →
      ∀ B, Trace_d M D H B → MeetsPair_d M D V B := by
  obtainₛ P,pow := ⟪𝒫(D)⟫
  let ρ := ((Definable.nilEnv D).push D).push V
  let φ : BinarySchema 2 := {
    code := closedₛ lower_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel A x : φ.denote ρ A x ↔ Lower_d M D V A x :=
    readₛ lower_sat_l M Z.1 ((ρ.push A).push x)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,rule,choose⟩ := selector Z hw inf P φ ρ rel
  refine ⟨F,rule,fun H h B tr p hp q hq cmp => ?_⟩
  obtain_dep ⟨s,sp,sq⟩ := cmp
  obtain_dep ⟨A,two,⟨f,hf⟩⟩ := Matrix.two_small Z hw p q
  have sub : M.MemberSubset A B := by
    intro x hx
    rcases (two x).mp hx with rfl | rfl
    · exact hp
    exact hq
  obtain_dep ⟨g,hg⟩ := inf.2
  obtain_dep ⟨r,rh,rd,good⟩ := choose H h A
    ((pow A).mpr (fun x hx => ((tr x).mp (sub x hx)).1))
    (fun x hx => ((tr x).mp (sub x hx)).2) (ZF.exists_compositionInjection zf pairs hf hg)
    ⟨s,sp.1,fun x hx => ((two x).mp hx).elim (fun e => e.symm ▸ sp.2.2) (fun e => e.symm ▸ sq)⟩
  exact ⟨r,(tr r).mpr ⟨rd,rh⟩,good p ((two p).mpr (.inl rfl)),good q ((two q).mpr (.inr rfl))⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
