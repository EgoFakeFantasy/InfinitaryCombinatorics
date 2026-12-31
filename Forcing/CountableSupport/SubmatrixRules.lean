import VerticalSupports

/-! Small set-valued operations and the traces closed under them. -/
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
variable (I : kpair_convention_l.Interpretation M)

/-- A rule associates at most ν outputs to a given small set
of inputs. No choice of an ambient elementary submodel is needed. -/
set_predicate Rule_d / rule_m (ν F) in M using I :=
  ⟪∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,ν) →
    ∃ Y, Formula.satisfies_cardinalLessOrEqual_iff(Y,ν) ∧
      ∀ y, entry_sat_l(A,y,F) → y ∈ Y⟫

set_predicate Stable_d / stable_m (ν F H) in M using I :=
  ⟪∀ A, A ⊆ H → Formula.satisfies_cardinalLessOrEqual_iff(A,ν) →
    ∀ y, entry_sat_l(A,y,F) → y ∈ H⟫
end

variable (M : Structure.{u}) in
set_predicate Trace_d / trace_m (D H B) in M :=
  ⟪∀ p, p ∈ B ↔ p ∈ D ∧ p ∈ H⟫

include Z in
theoremₛ trace (D H : M.Domain) : ∃ B, Trace_d M D H B := by
  obtainₛ B,law := ⟪p ∈ D | p ∈ H⟫
  exact ⟨B,law⟩

theoremₛ intersect (l : Stable_d pairs ν F H) (r : Stable_d pairs ν F K)
    (cut : Trace_d M H K T) : Stable_d pairs ν F T :=
  fun A sub size x ax => (cut x).mpr
    ⟨l A (fun y hy => ((cut y).mp (sub y hy)).1) size x ax,
     r A (fun y hy => ((cut y).mp (sub y hy)).2) size x ax⟩

/-- Combining rules preserves both the bound and their use
under arbitrary further intersections. -/
theoremₛ combine (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (l : Rule_d pairs ν F) (r : Rule_d pairs ν G) :
    ∃ K, Rule_d pairs ν K ∧
      ∀ H, Stable_d pairs ν K H ↔ Stable_d pairs ν F H ∧ Stable_d pairs ν G H := by
  obtainₛ K,un := ⟪F ∪ G⟫
  have e A y : ent A y K ↔ ent A y F ∨ ent A y G := by
    constructor
    · rintro ⟨u,tag,hu⟩
      rcases (un u).mp hu with hf | hg
      · exact .inl ⟨u,tag,hf⟩
      exact .inr ⟨u,tag,hg⟩
    rintro (⟨u,tag,h⟩ | ⟨u,tag,h⟩)
    · exact ⟨u,tag,(un u).mpr (.inl h)⟩
    exact ⟨u,tag,(un u).mpr (.inr h)⟩
  refine ⟨K,?_,fun H => ?_⟩
  · intro A size
    obtain_dep ⟨U,su,a⟩ := l A size
    obtain_dep ⟨V,sv,b⟩ := r A size
    obtainₛ W,h := ⟪U ∪ V⟫
    exact ⟨W,ZF.infinite_union_two_l pairs zf hw inf su sv h,
      fun y hy => (h y).mpr (((e A y).mp hy).imp (a y) (b y))⟩
  constructor
  · intro h
    exact ⟨fun A sub sm x hit => h A sub sm x ((e A x).mpr (.inl hit)),
      fun A sub sm x hit => h A sub sm x ((e A x).mpr (.inr hit))⟩
  rintro ⟨a,b⟩ A sub sm x hit
  exact ((e A x).mp hit).elim (a A sub sm x) (b A sub sm x)

/-- A partial function is a rule even when its domain is large. -/
theoremₛ functional (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (fn : M.IsSetFunction pairs F) : Rule_d pairs ν F := by
  intro A _
  by_cases ok : ∃ y, ent A y F
  · obtain_dep ⟨y,ay⟩ := ok
    obtain_dep ⟨Y,one,size⟩ := singleton_small Z hw inf y
    exact ⟨Y,size,fun x ax => (one x).mpr (fn.2 A x y ax ay)⟩
  exact ⟨ν,ZF.exists_inclusionInjection zf pairs (fun _ h => h),fun x ax => (ok ⟨x,ax⟩).elim⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
