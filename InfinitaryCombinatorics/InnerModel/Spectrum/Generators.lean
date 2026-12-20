import InfinitaryCombinatorics.InnerModel.Spectrum.Realization

/-! # Closed and nested initial generators

Smallness below τ is tested on all ultraproducts supported by the set.
The strict test on the complement of Bτ agrees with the weak test on
the original set. The closure test also includes repeated labels.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Generates / generates_m (w X F τ B) in M using I :=
  ⟪∀ D E, D ⊆ X → (∀ i, i ∈ E ↔ i ∈ D ∧ i ∉ B) →
    ((∀ ρ, On(w,X,F,D,ρ) → ρ ⊆ τ) ↔ (∀ ρ, On(w,X,F,E,ρ) → ρ ∈ τ))⟫

set_predicate Closed / closed_m (w X a F B) in M using I :=
  ⟪∀ i r, Formula.satisfies_orderedPairMem_iff(i,r,a) → (i ∈ B ↔ On(w,X,F,B,r))⟫

set_predicate Nested / nested_m (w X a F B) in M using I :=
  ⟪∀ σ D, AtMost(X,a,σ,D) → On(w,X,F,B,σ) → D ⊆ B⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ X a F τ B σ : M.Domain}

theoremₛ thresholdWith (law : LimitScales I) (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F)
    (reg : M.IsCofinality I τ τ) (cut : AtMost I X a τ B)
    (h : On I w X F B σ) : M.MemberSubset σ τ := by
  obtain_dep ⟨_, rs, U, ultra, bu, sc⟩ := h
  obtain_dep ⟨ν, _, rn, seq, _, test⟩ := classifyWith C law hw ord lab prog space ultra
  rw [Products.unique C ord space ultra.1 ultra.2.1 rs rn sc seq]
  exact (test τ B reg cut).mp bu

theoremₛ generatesWith (law : LimitScales I) (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F)
    (reg : M.IsCofinality I τ τ) (cut : AtMost I X a τ B) : Generates I w X F τ B := by
  intro D E sub diff
  have small : M.MemberSubset E X := fun i m => sub i ((diff i).mp m).1
  constructor
  · intro weak ρ support
    obtain_dep ⟨_, _, U, ultra, eu, _⟩ := support
    obtain_dep ⟨i, ie⟩ := ultra.2.1 E eu
    obtain_dep ⟨id, outside⟩ := (diff i).mp ie
    obtain_dep ⟨r, _, ir⟩ := lab.1.2.2 i (sub i id)
    have bound := weak r (onCoordinate C hw ord lab prog space sub id ir)
    exact (outside ((cut i).mpr ⟨sub i id, r, ir, bound⟩)).elim
  intro strict ρ support
  have db : M.MemberSubset D B := by
    intro i id
    obtain_dep ⟨r, _, ir⟩ := lab.1.2.2 i (sub i id)
    apply Classical.byContradiction
    intro no
    have rt := strict r (onCoordinate C hw ord lab prog space small
      ((diff i).mpr ⟨id, no⟩) ir)
    exact no ((cut i).mpr ⟨sub i id, r, ir, reg.1.1.transitive r rt⟩)
  obtain_dep ⟨inf, rr, U, ultra, du, sc⟩ := support
  have bu := ultra.1.2.2.1 D B du db (fun i m => ((cut i).mp m).1)
  exact thresholdWith C law hw ord lab prog space reg cut ⟨inf, rr, U, ultra, bu, sc⟩

theoremₛ closedNestedWith (law : LimitScales I) (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F)
    (reg : M.IsCofinality I τ τ) (cut : AtMost I X a τ B) :
    Closed I w X a F B ∧ Nested I w X a F B := by
  have test := fun {s} (h : On I w X F B s) => thresholdWith C law hw ord lab prog space reg cut h
  constructor
  · intro i r ir
    exact ⟨fun ib => onCoordinate C hw ord lab prog space (fun j m => ((cut j).mp m).1) ib ir,
      fun h => (cut i).mpr ⟨lab.1.input_mem_of_pairMember ir, r, ir, test h⟩⟩
  intro s D ds h i id
  obtain_dep ⟨ix, r, ir, rs⟩ := (ds i).mp id
  exact (cut i).mpr ⟨ix, r, ir, fun x m => test h x (rs x m)⟩

theoremₛ threshold (law : TailLaw I) (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F)
    (reg : M.IsCofinality I τ τ) (cut : AtMost I X a τ B)
    (h : On I w X F B σ) : M.MemberSubset σ τ :=
  thresholdWith C (limitsOfTails C law) hw ord lab prog space reg cut h

theoremₛ generates (law : TailLaw I) (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F)
    (reg : M.IsCofinality I τ τ) (cut : AtMost I X a τ B) : Generates I w X F τ B :=
  generatesWith C (limitsOfTails C law) hw ord lab prog space reg cut

theoremₛ closedNested (law : TailLaw I) (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F)
    (reg : M.IsCofinality I τ τ) (cut : AtMost I X a τ B) :
    Closed I w X a F B ∧ Nested I w X a F B :=
  closedNestedWith C (limitsOfTails C law) hw ord lab prog space reg cut

end InfinitaryCombinatorics.DoddJensen.Spectrum
