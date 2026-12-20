import InfinitaryCombinatorics.InnerModel.Spectrum.GammaFactors

/-! # Exact Γ spectrum at a singular base -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w μ δ θ σ τ t : M.Domain}

theoremₛ gamma_iff (law : TailLaw I) (hw : M.IsOmega w) (cm : M.IsCardinal I μ)
    (cf : M.IsCofinality I δ μ) (dm : M.mem δ μ) (next : M.IsHartogsNumber I t μ)
    (ct : M.IsCardinal I θ) (le : M.MemberSubset θ μ) (cs : M.IsCardinal I σ) :
    Gamma I w μ θ σ τ ↔ M.MemberSubset σ δ ∧ M.mem δ θ ∧ τ = t := by
  have info := successorInfo C hw ⟨cm, δ, dm, cf⟩ next
  constructor
  · rintro ⟨_, _, rt, X, a, U, F, ⟨b, bt, size⟩, _, lab, _, fil, proper, closed,
      sees, space, sc, _⟩
    have co : Unbounded I μ a := by
      intro ξ xm
      obtain_dep ⟨Y, yu, high⟩ := sees ξ xm
      obtain_dep ⟨i, iy⟩ := proper Y yu
      exact ⟨i, high i iy⟩
    have sd := meets_bound C lab cf cs fil proper closed sees fil.2.1
      (fun _ _ _ ir => lab.1.output_mem_of_pairMember ir)
    have db := cofinalityBound C cf (ct.1.mem bt) lab co size
    have dt : M.mem δ θ := by
      rcases KP.ordinal_trichotomy_l K cf.1.1 (ct.1.mem bt) with eq | lt | gt
      · exact eq.symm ▸ bt
      · exact ct.1.transitive b bt δ lt
      exact (KP.mem_irrefl_d K b (db b gt)).elim
    obtain_dep ⟨G, sp, _, tail⟩ := law w μ δ t X a hw cm cf dm next ⟨b, le b bt, size⟩ lab co
    have eq := Z.1.eq_of_same_members F G fun f => (space f).trans (sp f).symm
    subst G
    exact ⟨sd, dt, Products.unique C cm.1 space fil proper rt info.2 sc (transfer C sees tail)⟩
  rintro ⟨sd, dt, eq⟩
  subst t
  obtain_dep ⟨X, a, sub, size, lab, sorted, co, prog⟩ := sortedFactors C hw cm cf dm
  obtain_dep ⟨_, seq⟩ := cf.hasCofinalSequence
  obtain_dep ⟨U, fil, proper, _, sees, mem⟩ := filterOn C seq.isLimitOrdinal lab
    (D := X) (fun _ m => m) (by
      intro ξ xm
      obtain_dep ⟨i, r, ir, xr⟩ := co ξ xm
      exact ⟨i, r, lab.1.input_mem_of_pairMember ir, ir, xr⟩)
  obtain_dep ⟨F, space, _, tail⟩ := law w μ δ τ X a hw cm cf dm next ⟨δ, dm, size⟩ lab co
  have sc := transfer C sees tail
  have mt := (next.2 μ cm.1).mpr
    (ZF.exists_inclusionInjection Z I (source := μ) (fun _ m => m))
  exact ⟨mt, info.1, info.2, X, a, U, F, ⟨δ, dt, size⟩, sorted_injective C cm.1 sub lab sorted,
    lab, prog, fil, proper, tail_meets C lab cf sd mem, sees, space, sc,
    greatestOfScale C law hw cm.1 lab prog space fil proper mt info.1 info.2 sc⟩

end InfinitaryCombinatorics.DoddJensen.Spectrum
