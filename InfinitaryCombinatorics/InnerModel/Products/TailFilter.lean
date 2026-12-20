import InfinitaryCombinatorics.InnerModel.Products.FilterScale

/-! # The model's own filter of label tails -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Products
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ContainsTail / containsTail_m (D a Y ξ) in M using I :=
  ⟪∀ i r, Formula.satisfies_orderedPairMem_iff(i,r,a) → i ∈ D → ξ ∈ r → i ∈ Y⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ μ X a D : M.Domain}

theoremₛ filterOn (lim : M.IsLimitOrdinal μ) (lab : Labels I w κ X a)
    (sub : M.MemberSubset D X)
    (unb : ∀ ξ, M.mem ξ μ → ∃ i r, M.mem i D ∧ M.PairMember I i r a ∧ M.mem ξ r) :
    ∃ U, IsFilter_d X U ∧ Proper_d U ∧ M.mem D U ∧ Sees I μ a U ∧
      ∀ Y, M.mem Y U ↔ M.MemberSubset Y X ∧ ∃ ξ, M.mem ξ μ ∧ ContainsTail I D a Y ξ := by
  obtainₛ Q, pow := ⟪𝒫(X)⟫ via Z
  obtainₛ U, sep := ⟪Y ∈ Q | ∃ ξ ∈ μ, ContainsTail(D,a,Y,ξ)⟫ via Z using I
  have mem Y : M.mem Y U ↔ M.MemberSubset Y X ∧ ∃ ξ, M.mem ξ μ ∧ ContainsTail I D a Y ξ :=
    (sep Y).trans (and_congr (pow Y) Iff.rfl)
  obtain_dep ⟨z, zm⟩ := lim.2.1
  refine ⟨U, ⟨fun Y yu => ((mem Y).mp yu).1,
    (mem X).mpr ⟨fun _ h => h, z, zm, fun i _ _ m _ => sub i m⟩,
    ?_, ?_⟩, ?_, (mem D).mpr ⟨sub, z, zm, fun _ _ _ h _ => h⟩, ?_, mem⟩
  · intro B D bu bd dx
    obtain_dep ⟨_, ξ, xm, high⟩ := (mem B).mp bu
    exact (mem D).mpr ⟨dx, ξ, xm, fun i r ir id xr => bd i (high i r ir id xr)⟩
  · intro B D bu du
    obtain_dep ⟨bx, u, um, b⟩ := (mem B).mp bu
    obtain_dep ⟨_, v, vm, d⟩ := (mem D).mp du
    obtain_dep ⟨ξ, xm, ux, vx⟩ := commonCut C lim.1 um vm
    obtainₛ Y, sep := ⟪i ∈ B | i ∈ D⟫ via Z
    refine ⟨Y, (mem Y).mpr ⟨fun i iy => bx i ((sep i).mp iy).1, ξ, xm, ?_⟩,
      fun i iy => ((sep i).mp iy).1, fun i iy => ((sep i).mp iy).2⟩
    intro i r ir id xr
    have below {t} (tx : t = ξ ∨ M.mem t ξ) : M.mem t r :=
      tx.elim (fun e => e.symm ▸ xr) ((lab.2 i r ir).1.1.1.transitive ξ xr t)
    exact (sep i).mpr ⟨b i r ir id (below ux), d i r ir id (below vx)⟩
  · intro Y yu
    obtain_dep ⟨_, ξ, xm, high⟩ := (mem Y).mp yu
    obtain_dep ⟨i, r, id, ir, xr⟩ := unb ξ xm
    exact ⟨i, high i r ir id xr⟩
  intro ξ xm
  obtainₛ Y, sep := ⟪i ∈ X | ∃ r,
    Formula.satisfies_orderedPairMem_iff(i,r,a) ∧ ξ ∈ r⟫ via Z using I
  exact ⟨Y, (mem Y).mpr ⟨fun i iy => ((sep i).mp iy).1, ξ, xm,
    fun i r ir _ xr => (sep i).mpr ⟨lab.1.input_mem_of_pairMember ir, r, ir, xr⟩⟩,
    fun i iy => ((sep i).mp iy).2⟩

theoremₛ labelFilter (lim : M.IsLimitOrdinal μ)
    (lab : Labels I w μ X a) (unb : Unbounded I μ a) :
    ∃ U, IsFilter_d X U ∧ Proper_d U ∧ Sees I μ a U := by
  obtain_dep ⟨U, fil, proper, _, sees, _⟩ := filterOn C lim lab
    (D := X) (fun _ m => m) (by
      intro ξ xm
      obtain_dep ⟨i, r, ir, xr⟩ := unb ξ xm
      exact ⟨i, r, lab.1.input_mem_of_pairMember ir, ir, xr⟩)
  exact ⟨U, fil, proper, sees⟩

end InfinitaryCombinatorics.DoddJensen.Products
