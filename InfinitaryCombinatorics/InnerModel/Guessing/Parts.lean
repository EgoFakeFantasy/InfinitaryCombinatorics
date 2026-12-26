import InfinitaryCombinatorics.InnerModel.Guessing.Enumeration
import YesMetaZFC.SetTheory.FunctionSpaceConstruction

/-! # Counting the internal countably infinite subsets

Each such subset is the range of an internal sequence. An injection of
the ambient set into ν transports these sequences into the full ν^ω.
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

set_predicate Parts / parts_m (w X P) in M using I :=
  ⟪∀ T, T ∈ P ↔ Counted(w,X,T)⟫

set_predicate NamedRange / namedRange_m (F T f) in M using I :=
  ⟪f ∈ F ∧ Formula.satisfies_isRange_iff(T,f)⟫

set_predicate CountablePowers / countablePowers_m (w ν μ) in M using I :=
  ⟪∃ F G, Formula.satisfies_isFunctionSpace_iff(F,w,μ) ∧
    Formula.satisfies_isFunctionSpace_iff(G,w,ν) ∧
    Formula.satisfies_equinumerous_iff(F,μ) ∧ Below(G,μ)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w X P ν F : M.Domain}

theoremₛ parts_exist (w X : M.Domain) : ∃ P, Parts I w X P := by
  obtainₛ Q, pow := ⟪𝒫(X)⟫ via Z
  obtainₛ P, cut := ⟪T ∈ Q | Counted(w,X,T)⟫ via Z using I
  exact ⟨P,fun T => ⟨fun h => ((cut T).mp h).2,fun h =>
    (cut T).mpr ⟨(pow T).mpr h.1,h⟩⟩⟩

theoremₛ parts_bound (parts : Parts I w X P) (space : M.IsFunctionSpace I F w X) :
    M.CardinalLessOrEqual I P F := by
  let φ : BinarySchema 1 := ⟨closedₛ namedRange_m (.bound 2) (.bound 1) .newest⟩
  let env : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have read T f : φ.denote env T f ↔ NamedRange I F T f := readₛ namedRange_sat_l I ..
  refine code_bound C φ env read ?_ (fun _ _ h => h.1) (fun _ _ _ h g => h.2.eq Z.1 g.2)
  intro T m
  obtain ⟨sub,eq⟩ := (parts T).mp m
  obtain_dep ⟨f,bij⟩ := eq.symm Z I
  have fn := bij.1.1
  refine ⟨f,(space f).mpr ⟨fn.1,fn.2.1,?_⟩,?_⟩
  · intro i iw
    obtain_dep ⟨x,xt,ix⟩ := fn.2.2 i iw
    exact ⟨x,sub x xt,ix⟩
  intro x
  exact ⟨fun h => (bij.2 x h).imp fun _ g => g.2,fun ⟨_,ix⟩ => fn.output_mem_of_pairMember ix⟩

theoremₛ transport_sequences {G : M.Domain}
    (source : M.IsFunctionSpace I G w X) (space : M.IsFunctionSpace I F w ν)
    (le : M.CardinalLessOrEqual I X ν) : M.CardinalLessOrEqual I G F := by
  obtain_dep ⟨_,idw⟩ := Structure.Equinumerous.refl Z I w
  obtain_dep ⟨_,inj⟩ := le
  exact ZF.exists_functionSpaceTransportInjection Z I source space idw inj

theoremₛ parts_le (parts : Parts I w X P) (le : M.CardinalLessOrEqual I X ν)
    (space : M.IsFunctionSpace I F w ν) : M.CardinalLessOrEqual I P F := by
  obtain_dep ⟨_,seq⟩ := ZF.exists_functionSpace Z I w X
  exact transLE C (parts_bound C parts seq) (transport_sequences C seq space le)

end InfinitaryCombinatorics.DoddJensen.Guessing
