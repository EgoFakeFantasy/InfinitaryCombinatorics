import InfinitaryCombinatorics.InnerModel.Spectrum.Classification
import InfinitaryCombinatorics.InnerModel.Spectrum.CompleteFilter

/-! # Passing the cut calculation back to the original filter

An ultrafilter extending U need not preserve its completeness. What
does persist is the given scale. Its length determines the same cut
test in every extension. Reflect these tests to U before using closure.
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
variable {w κ X a F U V B τ μ : M.Domain}

include C in
theoremₛ reflected (hw : M.IsOmega w) (fil : IsFilter_d X U)
    (sub : M.MemberSubset B X)
    (h : ∀ V, Maximal_d X V → M.MemberSubset U V → M.mem B V) :
    M.mem B U := by
  refine Classical.byContradiction fun miss => ?_
  obtainₛ P, power := ⟪𝒫(X)⟫ via Z
  obtainₛ A, sep := ⟪x ∈ X | x ∉ B⟫ via Z
  obtain_dep ⟨G, gf, ug, ag, mem⟩ := adjoin_exists_d K power fil (B := A)
    (fun i m => ((sep i).mp m).1)
  have compl i : M.mem i B ↔ M.mem i X ∧ ¬ M.mem i A :=
    ⟨fun ib => ⟨sub i ib, fun ia => ((sep i).mp ia).2 ib⟩,
      fun p => Classical.byContradiction fun ni => p.2 ((sep i).mpr ⟨p.1, ni⟩)⟩
  obtain_dep ⟨V, ultra, ext⟩ := uf_extend_l C hw gf (adjoin_proper_d fil compl mem miss)
  have bv := h V ultra (fun Y m => ext Y (ug Y m))
  obtain_dep ⟨T, tv, ta, tb⟩ := ultra.1.2.2.2 A B (ext A ag) bv
  obtain_dep ⟨i, it⟩ := ultra.2.1 T tv
  exact ((sep i).mp (ta i it)).2 (tb i it)

theoremₛ transferScale (sub : M.MemberSubset U V) (sc : ViaScale I U F τ) :
    ViaScale I V F τ := by
  have lift f g (h : ViaLt I U f g) : ViaLt I V f g := by
    obtain_dep ⟨Y, yu, high⟩ := h
    exact ⟨Y, sub Y yu, high⟩
  obtain_dep ⟨S, fn, inc, co⟩ := sc
  refine ⟨S, fn, fun i j f g ij fi gj => lift f g (inc i j f g ij fi gj), ?_⟩
  intro f m
  obtain_dep ⟨j, g, jg, fg⟩ := co f m
  exact ⟨j, g, jg, lift f g fg⟩

theoremₛ cutTest (law : TailLaw I) (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F)
    (reg : M.IsCofinality I τ τ) (sc : ViaScale I U F τ)
    (ultra : Maximal_d X V) (sub : M.MemberSubset U V) :
    Expected I a τ ∧ ∀ γ B, M.IsCofinality I γ γ → AtMost I X a γ B →
      (M.mem B V ↔ M.MemberSubset τ γ) := by
  obtain_dep ⟨ν, _, rn, scale, val, test⟩ := classify C law hw ord lab prog space ultra
  rw [Products.unique C ord space ultra.1 ultra.2.1 reg rn (transferScale C sub sc) scale]
  exact ⟨val, test⟩

theoremₛ originalSees (hw : M.IsOmega w) (lab : Labels I w κ X a)
    (fil : IsFilter_d X U) (acc : Accumulates I a μ) (next : M.IsHartogsNumber I τ μ)
    (test : ∀ V, Maximal_d X V → M.MemberSubset U V → ∀ γ B,
      M.IsCofinality I γ γ → AtMost I X a γ B → (M.mem B V ↔ M.MemberSubset τ γ)) :
    Sees I μ a U := by
  intro ξ xm
  obtain_dep ⟨j, r, jr, xr, rm⟩ := acc.2.2 ξ xm
  have mt := (next.2 μ acc.1).mpr
    (ZF.exists_inclusionInjection Z I (source := μ) (fun _ m => m))
  obtain_dep ⟨D, cut⟩ := initialExists C X a r
  obtainₛ B, sep := ⟪i ∈ X | i ∉ D⟫ via Z
  obtainₛ P, pow := ⟪𝒫(X)⟫ via Z
  have bu := reflected C hw fil (B := B) (fun i m => ((sep i).mp m).1) (by
    intro V ultra ext
    refine (maximal_decides_d K (B := D) pow ultra
      (fun i m => ((cut i).mp m).1) sep).resolve_left ?_
    intro dv
    have tr := (test V ultra ext r D (lab.2 j r jr).2 cut).mp dv
    exact KP.mem_irrefl_d K r (tr r (next.1.transitive μ mt r rm)))
  refine ⟨B, bu, ?_⟩
  intro i ib
  obtain_dep ⟨ix, nd⟩ := (sep i).mp ib
  obtain_dep ⟨s, _, is'⟩ := lab.1.2.2 i ix
  refine ⟨s, is', ?_⟩
  rcases KP.ordinal_trichotomy_l K (lab.2 j r jr).1.1.1 (lab.2 i s is').1.1.1 with e | rs | sr
  · subst s
    exact (nd ((cut i).mpr ⟨ix, r, is', fun _ m => m⟩)).elim
  · exact (lab.2 i s is').1.1.1.transitive r rs ξ xr
  exact (nd ((cut i).mpr ⟨ix, s, is', (lab.2 j r jr).1.1.1.transitive s sr⟩)).elim

end InfinitaryCombinatorics.DoddJensen.Spectrum
