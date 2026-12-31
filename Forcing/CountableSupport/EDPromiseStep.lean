import EDPromiseLimit
import GuardrailChoice

/-! Assign the reals attached to ED side indices. An empty assignment and unused indices are permitted. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Eventual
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
section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Grow_d / grow_m (w γ R A S D g) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(g,w,w) ∧
    ∀ i, Formula.satisfies_isSequenceOfLength_iff(D,i) →
      (i ∈ γ → entry_sat_l(i,g,S)) ∧ ∀ h f U, Bounding.mark_sat_l(R,h,f,i) →
        entry_sat_l(h,U,A) → Protects_d(w,D,f,U,g)⟫

set_predicate Closed_d / closed_m (w μ R A S D) in M using I₀ :=
  ⟪Matrix.BaireRows_d(w,μ,D) ∧ S ⊆ D ∧
    ∀ h f i U g, Bounding.mark_sat_l(R,h,f,i) → entry_sat_l(h,U,A) →
      entry_sat_l(i,g,D) → Protects_d(w,D,f,U,g)⟫
end

variable (idx : Indices_d pairs w γ μ H F R) (filters : Available_d pairs w H A)
    (seed : Matrix.BaireRows_d pairs w γ S)
include idx filters seed

/-- Each index has at most one job. The initial promises are kept
verbatim. At a reserved limit index all arguments have already
received their interpretation. -/
theoremₛ grow (seq : M.IsSequenceOfLength pairs D i)
    (valid : ∀ j g, ent j g D → func g w w) :
    ∃ g, Grow_d pairs w γ R A S D g := by
  suffices at_i : ∃ g, func g w w ∧ (M.mem i γ → ent i g S) ∧
      ∀ h f U, mark R h f i → ent h U A → Protects_d M w D f U g by
    obtain_dep ⟨g,fg,work⟩ := at_i
    refine ⟨g,fg,fun j sj => ?_⟩
    have eq := Z.1.eq_of_same_members i j fun x => (seq.2.2 x).trans (sj.2.2 x).symm
    exact eq ▸ work
  by_cases assigned : ∃ h f, mark R h f i
  · obtain_dep ⟨h,f,key⟩ := assigned
    obtain ⟨hh,hf,_⟩ := decode Z idx key
    obtain_dep ⟨Y,fn⟩ := filters.1
    obtain_dep ⟨U,_,hu⟩ := fn.2.2 h hh
    obtain ⟨ultra,inf⟩ := filters.2 h hh U hu
    obtain_dep ⟨g,fg,test⟩ := promise_limit Z ⟨ultra,inf⟩ (idx.1 f hf) seq valid
    refine ⟨g,fg,fun hi => (KP.mem_irrefl_d kp i ((idx.2.2 h f i key).1 i hi)).elim,?_⟩
    intro a x V ix av
    obtain ⟨rfl,rfl⟩ := injective Z idx key ix
    exact fn.1.2 h U V hu av ▸ test
  have vacuous {g} : ∀ h f U, mark R h f i → ent h U A → Protects_d M w D f U g :=
    fun h f _ ix _ => (assigned ⟨h,f,ix⟩).elim
  by_cases hi : M.mem i γ
  · obtain_dep ⟨_,fn⟩ := seed.1
    obtain_dep ⟨g,_,ig⟩ := fn.2.2 i hi
    exact ⟨g,seed.2 i g ig,fun _ => ig,vacuous⟩
  obtainₛ g,bij := ⟪idₛ(w)⟫ using pairs
  exact ⟨g,bij.1.1,fun h => (hi h).elim,vacuous⟩

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
