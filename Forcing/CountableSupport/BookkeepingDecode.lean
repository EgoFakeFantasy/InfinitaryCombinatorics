import BookkeepingTasks
import DiagramGraphs

/-! Code a small family by a single subset of ν × (ω × ω). Read the sections independently, with no assumption on arbitrary scheduled names. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Bookkeeping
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
variable {π ℓ ν₀ ν₁ ν₂ ν₃ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ : M.Domain}
local_alias "times" => M.IsOrdinalMultiplication pairs
local_alias "plus" => M.IsOrdinalAddition pairs
variable (M : Structure.{u}) in
set_predicate Section_d / section_m (X i f) in M :=
  ⟪∀ v, v ∈ f ↔ entry_sat_l(i,v,X)⟫

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Reads_d / reads_m (w X i g) in M using I₀ :=
  ⟪∀ f, Formula.satisfies_isFunctionFromTo_iff(f,w,w) → Section_d(X,i,f) →
    Formula.satisfies_extensionalEq_iff_eq(g,f)⟫

set_predicate Decode_d / decode_m (w ξ X S) in M using I₀ :=
  ⟪BaireRows_d(w,ξ,S) ∧ ∀ i g, entry_sat_l(i,g,S) → Reads_d(w,X,i,g)⟫
end

/-- A malformed section can be filled arbitrarily. Every valid
section is mandatory, even when another row is malformed. -/
theoremₛ decode (w ξ X : M.Domain) : ∃ S, Decode_d pairs w ξ X S := by
  obtainₛ W,sp := ⟪w ⟶ w⟫ using pairs
  let ρ := ((Definable.nilEnv w).push w).push X
  let φ : BinarySchema 2 := {
    code := closedₛ reads_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i g : φ.denote ρ i g ↔ Reads_d pairs w X i g :=
    readₛ reads_sat_l pairs Z.1 ((ρ.push i).push g)
      (.bound 3) (.bound 2) (.bound 1) .newest

  obtain_dep ⟨S,fn,all⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := ξ) (Y := W) (by
    intro i _
    by_cases h : ∃ f, func f w w ∧ Section_d M X i f
    · obtain_dep ⟨f,ff,yes⟩ := h
      exact ⟨f,(sp f).mpr ff,(rel i f).mpr (fun g _ ok =>
        Z.1.eq_of_same_members f g (fun v => (yes v).trans (ok v).symm))⟩
    obtainₛ d,id' := ⟪idₛ(w)⟫ using pairs
    exact ⟨d,(sp d).mpr id'.1.1,(rel i d).mpr (fun f ff h' => (h ⟨f,ff,h'⟩).elim)⟩)
  exact ⟨S,⟨⟨W,fn⟩,fun _ g e => (sp g).mp (fn.output_mem_of_pairMember e)⟩,
    fun i g e => (rel i g).mp (all i g e)⟩

/-- Encode an arbitrary small family without choosing an enumeration
of length exactly ξ. This includes the empty family. -/
theoremₛ encode (box : prod N w w) (rect : prod L ν N) (inc : M.MemberSubset ξ ν)
    (size : card Y ξ) (real : ∀ f, M.mem f Y → func f w w) :
    ∃ X, M.MemberSubset X L ∧ ∀ f, M.mem f Y → ∃ i, M.mem i ξ ∧ Section_d M X i f := by
  obtain_dep ⟨h,fn,inj⟩ := size
  obtainₛ X,cut' := ⟪p ∈ L | ∃ i v, kpair_sat_l(p,i,v) ∧
    ∃ f ∈ Y, entry_sat_l(f,i,h) ∧ v ∈ f⟫
  refine ⟨X,fun p hp => ((cut' p).mp hp).1,?_⟩
  intro f hf
  obtain_dep ⟨i,hi,fi⟩ := fn.2.2 f hf
  refine ⟨i,hi,fun v => ⟨?_,?_⟩⟩
  · intro hv
    obtain_dep ⟨p,tag⟩ := (pairs).total i v
    exact ⟨p,tag,(cut' p).mpr ⟨(rect p).mpr
      ⟨i,inc i hi,v,graph_sub Z box (real f hf) v hv,tag⟩,i,v,tag,f,hf,fi,hv⟩⟩
  rintro ⟨p,tag,hp⟩
  obtain_dep ⟨_,_,_,key',g,_,gi,vg⟩ := (cut' p).mp hp
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag key'
  exact (inj g f i gi fi) ▸ vg

end Guardrail.Bookkeeping
end InfinitaryCombinatorics.CountableSupport
