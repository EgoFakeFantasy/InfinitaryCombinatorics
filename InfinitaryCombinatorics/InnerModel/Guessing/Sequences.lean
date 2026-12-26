import InfinitaryCombinatorics.InnerModel.Guessing.FunctionHits
import InfinitaryCombinatorics.InnerModel.Lists.Statement

/-! # Common choices for all stages below χ⁺

Each β < χ⁺ has a fixed injection into χ. Each possible club type τ ≤ χ
of cofinality ν has a fixed increasing cofinal ν-sequence. The latter
choice is indexed by the original type even at a shorter trace.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate AtInjection / atInjection_m (χ b g) in M using I :=
  ⟪Formula.satisfies_isInjectionFromTo_iff(g,b,χ)⟫

set_predicate AtSequence / atSequence_m (ν τ s) in M using I :=
  ⟪Formula.satisfies_isCofinality_iff(ν,τ) →
    Formula.satisfies_isCofinalOrdinalSequence_iff(s,ν,τ)⟫

def Injections (χ μ G : M.Domain) : Prop :=
  ∀ b, M.mem b μ → ∃ g, M.PairMember I b g G ∧ M.IsSetInjectionFromTo I g b χ ∧
    ∀ g', M.PairMember I b g' G → g' = g

def Sequences (χ ν L : M.Domain) : Prop :=
  ∀ τ, Endpoint τ χ → M.IsCofinality I ν τ →
    ∃ s, M.PairMember I τ s L ∧ M.IsCofinalOrdinalSequence I s ν τ ∧
      ∀ s', M.PairMember I τ s' L → s' = s

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {χ μ ν τ s : M.Domain}

theoremₛ injections (next : M.IsHartogsNumber I μ χ) :
    ∃ G, Injections I χ μ G := by
  let φ : BinarySchema 1 := ⟨closedₛ atInjection_m (.bound 2) (.bound 1) .newest⟩
  let env : Env M 1 := ⟨fun _ => χ,fun _ => χ⟩
  have read b g : φ.denote env b g ↔ AtInjection I χ b g := readₛ atInjection_sat_l I Z.1 ..
  obtain_dep ⟨_,G,fn,pick⟩ := choose_graph C φ env read (X := μ)
    (fun b h => (next.2 b (next.1.mem h)).mp h)
  refine ⟨G,?_⟩
  intro b h
  obtain_dep ⟨g,_,bg⟩ := fn.2.2 b h
  exact ⟨g,bg,pick b g bg,fun g' e => fn.1.2 b g' g e bg⟩

theoremₛ sequences (χ ν : M.Domain) :
    ∃ L, Sequences I χ ν L := by
  obtain_dep ⟨A,seg⟩ := closed_segment C χ
  let φ : BinarySchema 1 := ⟨closedₛ atSequence_m (.bound 2) (.bound 1) .newest⟩
  let env : Env M 1 := ⟨fun _ => ν,fun _ => ν⟩
  have read τ s : φ.denote env τ s ↔ AtSequence I ν τ s := readₛ atSequence_sat_l I Z.1 ..
  obtain_dep ⟨_,L,fn,pick⟩ := choose_graph C φ env read (X := A) (by
    intro τ _
    by_cases h : M.IsCofinality I ν τ
    · obtain_dep ⟨s,seq⟩ := h.hasCofinalSequence
      exact ⟨s,fun _ => seq⟩
    exact ⟨ν,fun cf => (h cf).elim⟩)
  refine ⟨L,?_⟩
  intro τ h cf
  obtain_dep ⟨s,_,ts⟩ := fn.2.2 τ ((seg τ).mpr h)
  exact ⟨s,ts,pick τ s ts cf,fun s' e => fn.1.2 τ s' s e ts⟩

theoremₛ index_above (seq : M.IsCofinalOrdinalSequence I s ν τ)
    {a : M.Domain} (at' : M.mem a τ) :
    ∃ i, M.mem i ν ∧ ∃ j, M.mem j τ ∧ M.PairMember I i j s ∧ M.mem a j := by
  obtain_dep ⟨R,ran,un⟩ := seq.isLimit.2.2
  obtain_dep ⟨j,jr,aj⟩ := (un a).mp at'
  obtain_dep ⟨i,ij⟩ := (ran j).mp jr
  have fn := seq.isSetFunctionFromTo
  exact ⟨i,fn.input_mem_of_pairMember ij,j,fn.output_mem_of_pairMember ij,ij,aj⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
