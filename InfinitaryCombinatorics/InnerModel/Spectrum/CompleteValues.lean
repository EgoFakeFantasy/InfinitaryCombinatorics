import InfinitaryCombinatorics.InnerModel.Spectrum.CompleteCuts

/-! # The σ-complete spectrum of a progressive family

Keep the factors. Among successors of strict accumulation points μ
keep exactly the additional values with σ ≤ cf μ.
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

set_predicate WithMeets / withMeets_m (w X F σ τ) in M using I :=
  ⟪Formula.satisfies_isInfiniteCardinal_iff(w,τ) ∧ Formula.satisfies_isCofinality_iff(τ,τ) ∧
    ∃ U, IsFilter_d(X,U) ∧ Proper_d(U) ∧ Meets(σ,U) ∧ ViaScale(U,F,τ)⟫

set_predicate Eligible / eligible_m (a σ τ) in M using I :=
  ⟪Factor(a,τ) ∨ ∃ μ δ, Accumulates(a,μ) ∧ Formula.satisfies_isCofinality_iff(δ,μ) ∧
    σ ⊆ δ ∧ hartogs_sat_l(τ,μ)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ X a F σ τ μ : M.Domain}

theoremₛ strictBelow {i r} (lab : Labels I w κ X a) (sing : M.IsSingularCardinal I μ)
    (next : M.IsHartogsNumber I τ μ) (nf : ¬ Factor I a τ)
    (ir : M.PairMember I i r a) (le : M.MemberSubset r τ) : M.mem r μ := by
  have reg := (lab.2 i r ir).2
  have rt : M.mem r τ := by
    rcases KP.ordinal_trichotomy_l K reg.1.1 next.1 with eq | h | h
    · subst r
      exact (nf ⟨i, ir⟩).elim
    · exact h
    exact (KP.mem_irrefl_d K τ (le τ h)).elim
  rcases KP.ordinal_trichotomy_l K reg.1.1 sing.1.1 with eq | rm | mr
  · subst r
    obtain_dep ⟨d, dm, cf⟩ := sing.2
    rcases reg.2.2 d cf.2.1 with eq | md
    · subst d
      exact (KP.mem_irrefl_d K μ dm).elim
    exact (KP.mem_irrefl_d K μ (sing.1.1.transitive d dm μ md)).elim
  · exact rm
  exact (ZF.cardinal_not_le_member_l I Z reg.1 mr ((next.2 r reg.1.1).mp rt)).elim

theoremₛ eligibleOfScale (law : TailLaw I) (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F)
    (cs : M.IsCardinal I σ) (h : WithMeets I w X F σ τ) : Eligible I a σ τ := by
  obtain_dep ⟨_, reg, U, fil, proper, closed, sc⟩ := h
  have test V (ultra : Maximal_d X V) (ext : M.MemberSubset U V) :=
    cutTest C law hw ord lab prog space reg sc ultra ext
  obtain_dep ⟨V, ultra, ext⟩ := uf_extend_l C hw fil proper
  by_cases nf : Factor I a τ
  · exact Or.inl nf
  obtain_dep ⟨m, acc, next⟩ := (test V ultra ext).1.resolve_left nf
  have sees := originalSees C hw lab fil acc next (fun W uw sw => (test W uw sw).2)
  obtain_dep ⟨D, cut⟩ := initialExists C X a τ
  have du := reflected C hw fil (B := D) (fun i m => ((cut i).mp m).1)
    (fun W uw sw => ((test W uw sw).2 τ D reg cut).mpr (fun _ h => h))
  obtain_dep ⟨B, low⟩ := belowExists C X a m
  obtainₛ b, res := ⟪a ↾ B⟫ using I via Z
  obtain_dep ⟨labels, co⟩ := restrictLabels C lab low acc res
  have sing := (singular C lab prog acc low labels co).1
  obtain_dep ⟨δ, _, cf⟩ := sing.2
  exact Or.inr ⟨m, δ, acc, cf, meets_bound C lab cf cs fil proper closed sees du
    (fun _ id _ ir => strictBelow C lab sing next nf ir (membersAtMost C lab cut id ir)), next⟩

theoremₛ scaleOfEligible (law : TailLaw I) (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F)
    (h : Eligible I a σ τ) : WithMeets I w X F σ τ := by
  rcases h with ⟨i, it⟩ | ⟨m, δ, acc, cf, le, next⟩
  · have ix := lab.1.input_mem_of_pairMember it
    obtainₛ P, one := ⟪{i}⟫ via Z
    have sub : M.MemberSubset P X := fun j m => ((one j).mp m).symm ▸ ix
    obtain_dep ⟨U, fil, mem⟩ := principal_exists_d Z X P sub
    have proper := (principal_proper_d mem sub).mpr ⟨i, (one i).mpr rfl⟩
    obtain_dep ⟨D, fibre⟩ := fibreExists C X a τ
    have du := (mem D).mpr ⟨fun j m => ((fibre j).mp m).1,
      fun j m => ((one j).mp m).symm ▸ (fibre i).mpr ⟨ix, it⟩⟩
    have info := lab.2 i τ it
    refine ⟨info.1, info.2, U, fil, proper, ?_,
      coordinateScale C hw ord lab prog space fibre proper du⟩
    intro T R _ fn
    exact ⟨P, (mem P).mpr ⟨sub, fun _ h => h⟩, fun _ B tb =>
      ((mem B).mp (fn.output_mem_of_pairMember tb)).2⟩
  obtain_dep ⟨D, cut⟩ := belowExists C X a m
  obtainₛ b, res := ⟪a ↾ D⟫ using I via Z
  obtain_dep ⟨low, co⟩ := restrictLabels C lab cut acc res
  have info := successorInfo C hw (singular C lab prog acc cut low co).1 next
  obtain_dep ⟨U, fil, proper, du, sees, mem⟩ := filterOn C (limitOrdinal C acc) lab
    (D := D) (fun i h => ((cut i).mp h).1) (by
      intro ξ xm
      obtain_dep ⟨i, r, ir, xr, rm⟩ := acc.2.2 ξ xm
      exact ⟨i, r, (cut i).mpr ⟨lab.1.input_mem_of_pairMember ir, r, ir, rm⟩, ir, xr⟩)
  exact ⟨info.1, info.2, U, fil, proper, tail_meets C lab cf le mem,
    limitScale C law hw ord lab prog space fil du cut acc sees next⟩

end InfinitaryCombinatorics.DoddJensen.Spectrum
