import InfinitaryCombinatorics.InnerModel.Products.Bounds
import InfinitaryCombinatorics.InnerModel.InclusionSentence

/-! # Covering produces a small cofinal family in the given product

One countable or uncountable block size between |X| and μ suffices.
The bound on the range of a section uses the size of the original
index set, without any progressivity requirement on the labels.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Products
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w μ δ X a F θ : M.Domain}

theoremₛ blocksAt (law : InclusionLaw I) (hw : M.IsOmega w)
    (cm : M.IsUncountableCardinal I w μ) (cf : M.IsCofinality I δ μ)
    (next : M.IsHartogsNumber I θ μ) (small : Smaller I X μ) :
    ∃ ν, M.mem ν μ ∧ M.CardinalLessOrEqual I X ν ∧ Blocks I μ ν θ := by
  obtain_dep ⟨ξ, xm, _, inj⟩ := small
  obtain_dep ⟨ν, nm, inf, ⟨_, high⟩, _⟩ := ZF.common_cardinal_l I Z cm.1.1 cm.2 xm xm
  refine ⟨ν, nm, ZF.exists_compositionInjection Z I inj high, ?_⟩
  have h := law w μ ν δ θ hw cm inf nm cf next
  rcases KP.ordinal_trichotomy_l K cf.1.1 inf.1.1 with e | dn | nd
  · exact (h.1 (fun _ m => e ▸ m)).1
  · exact (h.1 (inf.1.1.transitive δ dn)).1
  obtain_dep ⟨P, ⟨_, size⟩, cover⟩ := (h.2 nd).1
  have mt := (next.2 μ cm.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  obtainₛ _, inc := ⟪μ ↪ θ⟫ using I via (next.1.transitive μ mt)
  exact ⟨P, ZF.exists_compositionInjection Z I size inc, cover⟩

theoremₛ smallCofinal (law : InclusionLaw I) (hw : M.IsOmega w)
    (cm : M.IsUncountableCardinal I w μ) (cf : M.IsCofinality I δ μ)
    (next : M.IsHartogsNumber I θ μ) (small : Smaller I X μ)
    (lab : Labels I w μ X a) (space : Space I μ X a F) :
    ∃ H, M.CardinalLessOrEqual I H θ ∧ Cofinal I μ a F H := by
  obtain_dep ⟨ν, nm, xn, P, size, rows, cover⟩ := blocksAt C law hw cm cf next small
  let φ : BinarySchema 3 := ⟨closedₛ covers_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases μ (Fin.cases a (fun _ => F)), fun _ => μ⟩
  have read Y g : φ.denote ρ Y g ↔ Covers I μ a F Y g := readₛ covers_sat_l I ..
  obtain_dep ⟨G, gn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := P) (Y := F) (by
    intro Y yp
    obtain_dep ⟨g, high⟩ := liftBlock C hw cm.1.1 lab space
      (show Smaller I Y μ from ⟨ν, nm, (rows Y yp).2⟩)
    exact ⟨g, high.1, (read Y g).mpr high⟩)
  obtainₛ H, ran := ⟪ranₛ(G)⟫ via Z, gn
  refine ⟨H, ZF.range_size_l I Z next.1 size gn ran, ?_, ?_⟩
  · intro g m
    obtain_dep ⟨_, e⟩ := (ran g).mp m
    exact gn.output_mem_of_pairMember e
  intro f fm
  have fn := ((space f).mp fm).1
  obtainₛ R, rg := ⟪ranₛ(f)⟫ via Z, fn
  have sub : M.MemberSubset R μ :=
    fun x m => ((rg x).mp m).elim fun _ e => fn.output_mem_of_pairMember e
  obtain_dep ⟨Y, yp, inc⟩ := cover R sub (ZF.range_size_l I Z (cm.1.1.mem nm) xn fn rg)
  obtain_dep ⟨g, _, e⟩ := gn.2.2 Y yp
  exact ⟨g, (ran g).mpr ⟨Y, e⟩,
    ((read Y g).mp (pick Y g e)).2 f fm fun i x ix => inc x ((rg x).mpr ⟨i, ix⟩)⟩

end InfinitaryCombinatorics.DoddJensen.Products
