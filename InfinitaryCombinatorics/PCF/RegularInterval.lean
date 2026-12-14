import InfinitaryCombinatorics.PCF.StrongSpectrum
import InfinitaryCombinatorics.PCF.GammaNoHoles

/-!
# No holes for progressive regular intervals, with completeness

Abraham–Magidor, Cardinal Arithmetic, Theorem 3.9, with a version for
σ-complete ideals. There is no lower cutoff at the power of the index set.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ σ τ ν : Cardinal.{u}}

/-- The range contains every regular between two of its labels.
This is a convexity condition on the regulars only. -/
def RegularInterval (a : I → Cardinal.{u}) : Prop :=
  ∀ i j ν, ν.IsRegular → a i ≤ ν → ν ≤ a j → ν ∈ range a

theorem CompletePossible.of_coordinate (hr : ∀ i, (a i).IsRegular) (h : τ ∈ range a) :
    CompletePossible a σ τ := by
  obtain ⟨i,rfl⟩ := h
  exact (CompleteOn.coordinate hr (mem_univ i)).completePossible

/-- Representations at an accumulation point can be placed on the
original interval. Restrict the representing ideal above one original
label before using convexity; no condition on the other labels of the
witnessing representation is needed. -/
theorem RegularInterval.of_representation (ha : RegularInterval a)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hl : FactorLimit a μ)
    (h : GammaRepresentable μ (Order.succ #I) σ τ) :
    CompletePossible a σ τ := by
  obtain ⟨i,_,hi⟩ := hl.2 0 hl.1
  obtain ⟨_,_,ht,X,b,J,hx,_,hb,_,hμ,hj,hc,he,h,_⟩ := h
  let S := {x | a i < b x}
  obtain ⟨hk,htcf⟩ := restrict_tcf hb hj ht h (S := S) (he _ hi)
  have hs : CompletePossible (fun x : S => b x.val) σ τ :=
    ⟨ht,_,hk,complete_restrict hc S,htcf⟩
  refine hs.compose hr (fun j => ((mk_set_le S).trans (Order.lt_succ_iff.mp hx)).trans_lt (hp j)) ?_
  intro x
  obtain ⟨j,hj,_⟩ := hl.2 _ (hμ x.val)
  exact CompletePossible.of_coordinate hr (ha i j _ (hb x.val)
    (show a i < b x.val from x.property).le hj.le)

/-- Exact description, even for a nonstandard completeness threshold σ. -/
theorem RegularInterval.complete_iff (ha : RegularInterval a)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    CompletePossible a σ τ ↔ τ ∈ range a ∨
      ∃ μ, FactorLimit a μ ∧ GammaRepresentable μ (Order.succ #I) σ τ := by
  refine ⟨fun h => h.coordinate_or_limit hr hp,?_⟩
  rintro (h|⟨μ,hl,h⟩)
  · exact CompletePossible.of_coordinate hr h
  · exact ha.of_representation hr hp hl h

/-- The interval property extends to possible cofinalities using
σ-complete ideals, with no regularity hypothesis on σ. -/
theorem RegularInterval.complete_no_holes (ha : RegularInterval a)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (h : CompletePossible a σ τ) (i : I) (hn : ν.IsRegular)
    (hi : a i ≤ ν) (ht : ν ≤ τ) : CompletePossible a σ ν := by
  rcases h.coordinate_or_limit hr hp with ⟨j,rfl⟩ | ⟨μ,hl,hg⟩
  · exact CompletePossible.of_coordinate hr (ha i j _ hn hi ht)
  rcases lt_trichotomy ν μ with hlt | he | hgt
  · obtain ⟨j,hj,_⟩ := hl.2 ν hlt
    exact CompletePossible.of_coordinate hr (ha i j _ hn hi hj.le)
  · exact (hg.1.not_isRegular (he ▸ hn)).elim
  · exact ha.of_representation hr hp hl (hg.no_holes hn hgt ht)

/-- The entire ordinary spectrum between any two possible cofinalities
contains every regular in between. Includes finite intervals, repeated
labels and the case where the range has a largest element. -/
theorem RegularInterval.no_holes (ha : RegularInterval a)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hm : Possible a μ) (ht : Possible a τ) (hn : ν.IsRegular)
    (hl : μ ≤ ν) (hu : ν ≤ τ) : Possible a ν := by
  obtain ⟨i,hi⟩ := hm.lower hr
  exact (ha.complete_no_holes hr hp ((completePossible_aleph0_iff hr).mpr ht)
    i hn (hi.trans hl) hu).possible hr

end InfinitaryCombinatorics.PCF
