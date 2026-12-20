import InfinitaryCombinatorics.InnerModel.StrictFamilies
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! # Products with internal regular labels

X is the index set and a maps X to the regular cardinals below μ.
All comparisons on sections are strict over an entire tail of labels.
The cofinality of the labels, when required, is a separate condition.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Products
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Labels / labels_m (w μ X a) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(a,X,μ) ∧
    ∀ i r, Formula.satisfies_orderedPairMem_iff(i,r,a) →
      Formula.satisfies_isInfiniteCardinal_iff(w,r) ∧ Formula.satisfies_isCofinality_iff(r,r)⟫

set_predicate Unbounded / unbounded_m (μ a) in M using I :=
  ⟪∀ ξ ∈ μ, ∃ i r, Formula.satisfies_orderedPairMem_iff(i,r,a) ∧ ξ ∈ r⟫

set_predicate Section / section_m (μ X a f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,X,μ) ∧ ∀ i r x,
    Formula.satisfies_orderedPairMem_iff(i,r,a) → Formula.satisfies_orderedPairMem_iff(i,x,f) →
    x ∈ r⟫

set_predicate Space / space_m (μ X a F) in M using I :=
  ⟪∀ f, f ∈ F ↔ Section(μ,X,a,f)⟫

set_predicate TailLt / tailLt_m (μ a f g) in M using I :=
  ⟪∃ ξ ∈ μ, ∀ i r x y, Formula.satisfies_orderedPairMem_iff(i,r,a) → ξ ∈ r →
    Formula.satisfies_orderedPairMem_iff(i,x,f) → Formula.satisfies_orderedPairMem_iff(i,y,g) → x ∈ y⟫

set_predicate Directed / directed_m (μ a F) in M using I :=
  ⟪∀ B, B ⊆ F → Formula.satisfies_cardinalLessOrEqual_iff(B,μ) →
    ∃ g ∈ F, ∀ f ∈ B, TailLt(μ,a,f,g)⟫

set_predicate Increasing / increasing_m (μ a S) in M using I :=
  ⟪∀ i j f g, i ∈ j → Formula.satisfies_orderedPairMem_iff(i,f,S) →
    Formula.satisfies_orderedPairMem_iff(j,g,S) → TailLt(μ,a,f,g)⟫

set_predicate Scale / scale_m (μ a F θ) in M using I :=
  ⟪∃ S, Formula.satisfies_isFunctionFromTo_iff(S,θ,F) ∧ Increasing(μ,a,S) ∧
    ∀ f ∈ F, ∃ j g, Formula.satisfies_orderedPairMem_iff(j,g,S) ∧ TailLt(μ,a,f,g)⟫

set_predicate Value / value_m (μ X a θ) in M using I :=
  ⟪∃ F, Space(μ,X,a,F) ∧ Directed(μ,a,F) ∧ Scale(μ,a,F,θ)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w μ X a F f g h i r : M.Domain}

theoremₛ spaceExists (μ X a : M.Domain) : ∃ F, Space I μ X a F := by
  obtainₛ H, maps := ⟪X ⟶ μ⟫ using I via Z
  obtainₛ F, sep := ⟪f ∈ H | Section(μ,X,a,f)⟫ via Z using I
  exact ⟨F, fun f => (sep f).trans ⟨And.right, fun s => ⟨(maps f).mpr s.1, s⟩⟩⟩

theoremₛ nonemptyCoordinate (hw : M.IsOmega w) (lab : Labels I w μ X a)
    (ir : M.PairMember I i r a) : ∃ x, M.mem x r := by
  obtain_dep ⟨z, _, zw⟩ := hw.1.1
  obtain_dep ⟨_, inj⟩ := (lab.2 i r ir).1.2
  obtain_dep ⟨x, xr, _⟩ := inj.1.2.2 z zw
  exact ⟨x, xr⟩

include C in
theoremₛ commonCut {u v : M.Domain} (ord : M.IsOrdinal μ) (um : M.mem u μ) (vm : M.mem v μ) :
    ∃ ξ, M.mem ξ μ ∧ (u = ξ ∨ M.mem u ξ) ∧ (v = ξ ∨ M.mem v ξ) := by
  rcases ord.compare_eq_l Z.1 um vm with rfl | uv | vu
  · exact ⟨u, um, Or.inl rfl, Or.inl rfl⟩
  · exact ⟨v, vm, Or.inr uv, Or.inl rfl⟩
  exact ⟨u, um, Or.inl rfl, Or.inr vu⟩

theoremₛ transitive (ord : M.IsOrdinal μ) (lab : Labels I w μ X a)
    (mid : Section I μ X a g) (last : Section I μ X a h)
    (fg : TailLt I μ a f g) (gh : TailLt I μ a g h) :
    TailLt I μ a f h := by
  obtain_dep ⟨u, um, first⟩ := fg
  obtain_dep ⟨v, vm, second⟩ := gh
  obtain_dep ⟨ξ, xμ, ux, vx⟩ := commonCut C ord um vm
  refine ⟨ξ, xμ, ?_⟩
  intro j d x z jd xd jx jz
  obtain_dep ⟨y, _, jy⟩ := mid.1.2.2 j (lab.1.input_mem_of_pairMember jd)
  have dOrd := (lab.2 j d jd).1.1.1
  have below {t} (tx : t = ξ ∨ M.mem t ξ) : M.mem t d :=
    tx.elim (fun e => e.symm ▸ xd) (dOrd.transitive ξ xd t)
  exact (dOrd.mem (last.2 j d z jd jz)).transitive y (second j d y z jd (below vx) jy jz)
    x (first j d x y jd (below ux) jx jy)

end InfinitaryCombinatorics.DoddJensen.Products
