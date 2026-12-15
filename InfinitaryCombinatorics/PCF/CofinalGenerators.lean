import InfinitaryCombinatorics.PCF.TailWitnesses
import InfinitaryCombinatorics.PCF.PpGeneratorTails

/-!
# A cofinal generator at a cut

Cofinality of a support below a singular μ yields a possible label
≤ pp(μ) whose generator still meets the same support cofinally. We
need *both* facts about the same label. In particular, if all such
labels are at least a prescribed regular τ and pp(μ) ≤ τ, then the
τ generator contains a final segment of the support.

This is the local transfer step for Gitik–Schindler–Shelah, Sh:805,
§2. It does not convert an unrestricted range condition into an
automatic bound on the spectrum of a prefix.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {S T : Set I}
  {B : Cardinal.{u} → Set I} {μ σ ν τ : Cardinal.{u}}

/-- Labels hit every terminal interval strictly below μ. The support
itself may contain additional high labels. -/
def CofinalAt (a : I → Cardinal.{u}) (S : Set I) (μ : Cardinal.{u}) : Prop :=
  ∀ ξ < μ, ∃ i ∈ S, ξ < a i ∧ a i < μ

theorem CofinalAt.mono (h : CofinalAt a S μ) (hST : S ⊆ T) : CofinalAt a T μ := by
  intro ξ hξ
  obtain ⟨i,hi,h⟩ := h ξ hξ
  exact ⟨i,hST hi,h⟩

/-- Restrict the ideal to its chosen support *before* imposing
the pointwise bound on the factors. -/
theorem TailWitness.restrict (h : TailWitness a S μ σ ν)
    (hr : ∀ i, (a i).IsRegular) :
    TailWitness (fun i : S => a i.val) univ μ σ ν := by
  obtain ⟨hv,K,hk,hc,he,hl,htcf⟩ := h
  obtain ⟨hj,hj'⟩ := restrict_tcf hr hk hv htcf he
  refine ⟨hv,_,hj,complete_restrict hc S,?_,?_,hj'⟩
  · exact (K.restrictAlong (Subtype.val : S → I)).eventually_of_forall (fun _ => trivial)
  intro ξ hξ
  apply K.subset_small (hl _ hξ)
  rintro _ ⟨i,rfl,hi⟩
  exact hi

theorem CofinalAt.generator (h : CofinalAt a S μ) (hm : μ.IsSingular)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hB : ∀ ν, Generates a ν (B ν)) :
    ∃ ν, μ < ν ∧ ν ≤ pseudopower μ ∧ OnSupport a S ν ∧ CofinalAt a (S ∩ B ν) μ := by
  have hσ := (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le
  obtain ⟨W,hW,hw,ν,hν⟩ := tailWitness_of_cofinal (S := {i ∈ S | a i < μ}) hm hr hp hσ
    (fun ξ hξ => by
      obtain ⟨i,hi,hl,hu⟩ := h ξ hξ
      exact ⟨i,⟨hi,hu⟩,hl⟩)
  have hrep := (hν.restrict hr).representable hm hm.cof_ord_lt
    (fun i => hr i.val) (fun i => (hW i.property).2) (mk_univ.trans_le hw)
  have ht := (hν.completeOn (T := S) hm.pos (fun _ hi _ => (hW hi).1)).onSupport hr
  refine ⟨ν,hrep.2.1,hrep.le_pp.trans_eq (ppGammaStrict_cof hm),ht,fun ξ hξ => ?_⟩
  obtain ⟨hv,K,hk,_,he,hl,htcf⟩ := hν
  have hb := (hB ν).eventually_of_tcf hr hp hv htcf
  by_contra hn
  exact hk.not_eventually_of_forall_not
    (fun i hi => hn ⟨i,⟨(hW hi.1).1,hi.2.1⟩,hi.2.2,(hW hi.1).2⟩)
    (K.eventually_and he (K.eventually_and hb (hl ξ hξ)))

/-- A matching lower bound on the generators that meet S cofinally
is enough. A larger label on a bounded part of S causes no trouble. -/
theorem CofinalAt.pin (h : CofinalAt a S μ) (hm : μ.IsSingular)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hB : ∀ ν, Generates a ν (B ν)) (hu : pseudopower μ ≤ τ)
    (hl : ∀ ν, μ < ν → ν ≤ pseudopower μ → CofinalAt a (S ∩ B ν) μ → τ ≤ ν) :
    OnSupport a S τ ∧ ∃ ξ < μ, ∀ i ∈ S, ξ < a i → a i < μ → i ∈ B τ := by
  obtain ⟨ν,hν,hb,hw,hcof⟩ := h.generator hm hr hp hB
  have heq : ν = τ := le_antisymm (hb.trans hu) (hl ν hν hb hcof)
  subst ν
  refine ⟨hw,?_⟩
  by_contra! hn
  have hmiss : CofinalAt a (S \ B τ) μ := by
    intro ξ hξ
    obtain ⟨i,hi,hlo,hhi,hnot⟩ := hn ξ hξ
    exact ⟨i,⟨hi,hnot⟩,hlo,hhi⟩
  obtain ⟨ρ,hρ,hb',_,hc⟩ := hmiss.generator hm hr hp hB
  obtain rfl := le_antisymm (hb'.trans hu)
    (hl ρ hρ hb' (hc.mono (fun _ hi => ⟨hi.1.1,hi.2⟩)))
  obtain ⟨i,hi,_⟩ := hc 0 hm.pos
  exact hi.1.2 hi.2

end InfinitaryCombinatorics.PCF
