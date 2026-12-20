import InfinitaryCombinatorics.InnerModel.Spectrum.Classification

/-! # Both kinds of possible cofinalities are realized

Use the given coordinate on any support containing it. For a limit,
generate the tail filter on the strict initial segment and extend it
by the existing internal ultrafilter theorem.
-/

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
variable {w κ X a F B i μ τ : M.Domain}

theoremₛ onCoordinate (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F)
    (sub : M.MemberSubset B X) (ib : M.mem i B) (it : M.PairMember I i τ a) :
    On I w X F B τ := by
  obtainₛ P, one := ⟪{i}⟫ via Z
  have inside : M.MemberSubset P X := fun j m => ((one j).mp m).symm ▸ sub i ib
  obtain_dep ⟨V, fil, mem⟩ := principal_exists_d Z X P inside
  have proper := (principal_proper_d mem inside).mpr ⟨i, (one i).mpr rfl⟩
  obtain_dep ⟨U, ultra, ext⟩ := uf_extend_l C hw fil proper
  have large B (bx : M.MemberSubset B X) (hi : M.mem i B) : M.mem B U :=
    ext B ((mem B).mpr ⟨bx, fun j m => ((one j).mp m).symm ▸ hi⟩)
  obtain_dep ⟨D, fibre⟩ := fibreExists C X a τ
  have du := large D (fun j m => ((fibre j).mp m).1) ((fibre i).mpr ⟨sub i ib, it⟩)
  have info := lab.2 i τ it
  exact ⟨info.1, info.2, U, ultra, large B sub ib,
    coordinateScale C hw ord lab prog space fibre ultra.2.1 du⟩

theoremₛ onLimitWith (law : LimitScales I) (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F)
    (acc : Accumulates I a μ) (next : M.IsHartogsNumber I τ μ) : On I w X F X τ := by
  obtain_dep ⟨D, cut⟩ := belowExists C X a μ
  obtainₛ b, res := ⟪a ↾ D⟫ using I via Z
  obtain_dep ⟨low, co⟩ := restrictLabels C lab cut acc res
  have info := successorInfo C hw (singular C lab prog acc cut low co).1 next
  obtain_dep ⟨V, fil, proper, dv, high, _⟩ := filterOn C (limitOrdinal C acc) lab
    (D := D) (fun i m => ((cut i).mp m).1) (by
      intro ξ xm
      obtain_dep ⟨i, r, ir, xr, rm⟩ := acc.2.2 ξ xm
      exact ⟨i, r, (cut i).mpr ⟨lab.1.input_mem_of_pairMember ir, r, ir, rm⟩, ir, xr⟩)
  obtain_dep ⟨U, ultra, ext⟩ := uf_extend_l C hw fil proper
  have sees : Sees I μ a U := by
    intro ξ xm
    obtain_dep ⟨Y, yv, h⟩ := high ξ xm
    exact ⟨Y, ext Y yv, h⟩
  exact ⟨info.1, info.2, U, ultra, ultra.1.2.1,
    law hw ord lab prog space ultra (ext D dv) cut acc sees next⟩

theoremₛ spectrumWith (law : LimitScales I) (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F) :
    On I w X F X τ ↔ Expected I a τ := by
  constructor
  · rintro ⟨_, rt, U, ultra, _, sc⟩
    obtain_dep ⟨ν, _, reg, h, value, _⟩ := classifyWith C law hw ord lab prog space ultra
    rw [Products.unique C ord space ultra.1 ultra.2.1 rt reg sc h]
    exact value
  rintro (⟨i, it⟩ | ⟨μ, acc, next⟩)
  · exact onCoordinate C hw ord lab prog space (fun _ h => h) (lab.1.input_mem_of_pairMember it) it
  exact onLimitWith C law hw ord lab prog space acc next

theoremₛ onLimit (law : TailLaw I) (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F)
    (acc : Accumulates I a μ) (next : M.IsHartogsNumber I τ μ) : On I w X F X τ :=
  onLimitWith C (limitsOfTails C law) hw ord lab prog space acc next

theoremₛ spectrum (law : TailLaw I) (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F) :
    On I w X F X τ ↔ Expected I a τ :=
  spectrumWith C (limitsOfTails C law) hw ord lab prog space

end InfinitaryCombinatorics.DoddJensen.Spectrum
