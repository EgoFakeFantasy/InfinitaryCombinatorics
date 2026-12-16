import InfinitaryCombinatorics.PCF.SpectralKernel
import InfinitaryCombinatorics.PCF.StrongSpectrum

/-!
# The two singular cuts of a failed spectral kernel

When the original generators are unsplit the same ultrafilter must
approach two *different* singular cuts. It cannot concentrate on one
raw label, or on one of the chosen higher labels. Its second
cofinality belongs to the original spectrum and its projected labels
are eventually supported on every generator at that cofinality.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I : Type u} {a : I → Cardinal.{u}} {X : Type v}
  {b : X → Cardinal.{u}} {B : X → Set I} {y : X}
  {U : Ideal I} {τ : Cardinal.{u}}

/-- Keep the original ultrafilter on both traces. In the absence of
a heavy fibre the least positive cut is singular, and restricting
the same true cofinality produces a representation there. -/
theorem singular_cut_of_light_fibres (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hu : U.IsUltrafilterDual)
    (ht : τ.IsRegular) (hc : HasTrueCofinality (frame a U) (length τ))
    (hf : ∀ ρ, U.Small (fun i => a i = ρ)) :
    ∃ μ, U.Eventually (fun i => a i < μ) ∧ (∀ ρ < μ, U.Eventually (fun i => ρ < a i)) ∧
      GammaRepresentable μ (Order.succ #I) ℵ₀ τ := by
  let D := {ν : Cardinal.{u} | ¬ U.Small (fun i => a i ≤ ν)}
  obtain ⟨L,hL⟩ := Cardinal.bddAbove_of_small (s := range a)
  have hb : L ∈ D := fun h =>
    hu.isProper (U.subset_small h fun i _ => hL (mem_range_self i))
  obtain ⟨μ,hn,hmin⟩ := Cardinal.lt_wf.has_min D ⟨L,hb⟩
  let T := {i | a i < μ}
  have ht' : ¬ U.Small (· ∈ T) := fun hx => hn
    (U.subset_small (U.union_small hx (hf μ)) fun i hi => lt_or_eq_of_le (show a i ≤ μ from hi))
  have hb' (ξ) (hξ : ξ < μ) : U.Small (fun i => a i ≤ ξ) :=
    Classical.byContradiction fun h => hmin ξ h hξ
  have hl : FactorLimit a μ := by
    constructor
    · by_contra! hn'
      exact ht' (U.subset_small U.empty_small fun i hi =>
        (hn'.trans zero_le).not_gt (show a i < μ from hi))
    intro ξ hξ
    by_contra! h
    exact ht' (U.subset_small (hb' ξ hξ) fun i hi => le_of_not_gt fun hlt => (h i hlt).not_gt hi)
  have hT : U.Eventually (· ∈ T) := (hu.small_or_compl_small (· ∈ T)).resolve_left ht'
  obtain ⟨hk,hc'⟩ := restrict_tcf hr hu.isProper ht hc hT
  refine ⟨μ,hT,fun ξ hξ => U.subset_small (hb' ξ hξ) (fun _ h => le_of_not_gt h),
    GammaRepresentable.of_product (hl.singular hr hp)
      (Order.succ_le_iff.mpr (hl.size hp).2) (Order.lt_succ_iff.mpr (mk_set_le T))
      (fun i : T => hr i.val) (fun i => i.property) hk (complete_aleph0 _) ?_ ht hc'⟩
  intro ξ hξ
  apply U.subset_small (hb' ξ hξ)
  rintro _ ⟨i,rfl,hi⟩
  exact le_of_not_gt hi

/-- A projected sequence representing τ must eventually be supported
on any generator at τ. This is the direction of the Fubini comparison
needed for a diagonal obstruction, even if the spectrum is huge. -/
theorem projected_generator {c : I → Cardinal.{u}} {T : Set I}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hu : U.IsUltrafilterDual) (hp' : ∀ i, Possible a (c i))
    (hc : HasTrueCofinality (frame c U) (length τ)) (hg : Generates a τ T) :
    U.Eventually fun i => OnSupport a T (c i) := by
  choose D hD ht using fun i => (hp' i).2
  have h := ultra_generator hr hp hg (hu.fubini D hD) (fubini_tcf hr hp D hD ht hu hc)
  exact U.subset_small ((hu.small_or_compl_small _).resolve_right h)
    fun i hi => by_contra fun hn => hi ⟨D i,hD i,hn,ht i⟩

/-- Every failed kernel of an unsplit presentation has a witness
with two distinct singular cuts. The escaping outer labels are
themselves in the original spectrum. -/
theorem SpectralLeak.two_cuts (h : SpectralLeak a b B y)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : Function.Injective b) (hw : ∀ x, Possible a (b x))
    (hs : ∀ x, UnsplitSpectrum a (B x)) :
    ∃ (U : Ideal I) (q : I → X) (χ ν τ : Cardinal.{u}), U.IsUltrafilterDual ∧
      HasTrueCofinality (frame a U) (length (b y)) ∧
      (∀ i, b y < b (q i) ∧ OnSupport a (B (q i)) (b y)) ∧
      (U.Eventually fun i => i ∉ B (q i)) ∧ χ < b y ∧ b y < ν ∧ ν < τ ∧
      U.Eventually (fun i => a i < χ) ∧ (∀ ρ < χ, U.Eventually (fun i => ρ < a i)) ∧
      U.Eventually (fun i => b (q i) < ν) ∧ (∀ ρ < ν, U.Eventually (fun i => ρ < b (q i))) ∧
      GammaRepresentable χ (Order.succ #I) ℵ₀ (b y) ∧
      GammaRepresentable ν (Order.succ #I) ℵ₀ τ ∧ Possible a τ ∧
      HasTrueCofinality (frame (b ∘ q) U) (length τ) ∧
      ∀ T, Generates a τ T → U.Eventually fun i => OnSupport a T (b (q i)) := by
  classical
  obtain ⟨U,q,hu,ht,hq,he⟩ := h
  have sm (x : I) : U.Small (· ∉ B (q x)) := by
    by_contra hn
    exact hs _ _ (hq x).2 ⟨U,hu,hn,ht⟩
  have hf (ρ) : U.Small (fun i => a i = ρ) := by
    by_contra hn
    have hv : ρ = b y := by
      obtain ⟨hk,hc⟩ := restrict_tcf hr hu.isProper (hw y).1 ht (S := {i | a i = ρ})
        ((hu.small_or_compl_small _).resolve_left hn)
      let F := {i | a i = ρ}
      have hf : F.Nonempty := by
        by_contra hn'
        exact hn (U.subset_small U.empty_small fun i hi => hn' ⟨i,hi⟩)
      obtain ⟨i,hi⟩ := hf
      have heq : (fun j : F => a j.val) = fun _ => a i :=
        funext fun j => (show a j.val = ρ from j.property).trans (Eq.symm hi)
      rw [heq] at hc
      exact (Eq.symm hi).trans (unique_tcf _ (constant_tcf (hr i)
        ((mk_set_le F).trans_lt (hp i)) hk) hc)
    apply hn
    apply U.subset_small he
    intro i hi hni
    exact hni ((hs _).closed hr |>.subset (show OnSupport a (B (q i)) (a i) by
      rw [show a i = ρ from hi,hv]; exact (hq i).2))
  have hqf (ρ) : U.Small (fun i => b (q i) = ρ) := by
    by_cases hn : ∃ x, b (q x) = ρ
    · obtain ⟨x,hx⟩ := hn
      apply U.subset_small (U.union_small he (sm x))
      intro i hi
      by_cases hs' : i ∈ B (q x)
      · left
        have eq := hb ((show b (q i) = ρ from hi).trans hx.symm)
        exact fun h' => h' (eq.symm ▸ hs')
      exact Or.inr hs'
    exact U.subset_small U.empty_small fun i hi => hn ⟨i,hi⟩
  obtain ⟨χ,hχ,hχ',hg⟩ := singular_cut_of_light_fibres hr hp hu (hw y).1 ht hf
  have reg (i) : ((b ∘ q) i).IsRegular := (hw _).1
  have prog (i) : #I < (b ∘ q) i := by
    obtain ⟨j,hj⟩ := (hw (q i)).lower hr
    exact (hp j).trans_le hj
  obtain ⟨τ,hτ,ht'⟩ := ultra_tcf_indexed reg hu
  obtain ⟨ν,hν,hν',hg'⟩ := singular_cut_of_light_fibres reg prog hu hτ ht' hqf
  have hv : b y < ν := by
    by_contra! hh
    exact hu.isProper (U.subset_small hν fun i _ h' => (hq i).1.not_ge (le_trans (le_of_lt h') hh))
  refine ⟨U,q,χ,ν,τ,hu,ht,hq,he,hg.2.1,hv,hg'.2.1,hχ,hχ',hν,hν',hg,hg',
    possible_of_possible hr hp (fun i => hw (q i)) ⟨hτ,U,hu,ht'⟩,
    ht',fun T hT => projected_generator hr hp hu (fun i => hw (q i)) ht' hT⟩

/-- Unconditional obstruction to failure of the full existence
statement. Given any sufficiently short list of possible labels,
one obtains two separated singular cuts and a represented inner
label *outside* that list. The upper representation is not merely
a regular cardinal above the cut: it lies in the same spectrum. -/
theorem two_cuts_of_no_spectralSystem {L : Type u} {k : L → Cardinal.{u}}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hl : (range a ∩ Iic #L).Finite) (hk : ∀ t, Possible a (k t))
    (hn : ¬ ∃ C, SpectralSystem a (fun x : {ρ // Possible a ρ} => x.val) C) :
    ∃ χ η ν τ, χ < η ∧ η < ν ∧ ν < τ ∧ η ∉ range k ∧
      GammaRepresentable χ (Order.succ #I) ℵ₀ η ∧
      GammaRepresentable ν (Order.succ #I) ℵ₀ τ ∧ Possible a η ∧ Possible a τ := by
  let b := fun x : {ρ // Possible a ρ} => x.val
  obtain ⟨B,hg,hu,hk'⟩ := unsplit_without_listed_leaks hr hp hl hk b
  have hmain := spectralSystem_iff_no_leak (b := b) hr hp Subtype.val_injective
    (fun τ => ⟨fun h => ⟨⟨τ,h⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.property⟩)
  have ex : ∃ y, SpectralLeak a b B y := by
    by_contra! h
    exact hn (hmain.mpr ⟨B,hg,hu,h⟩)
  obtain ⟨y,h⟩ := ex
  obtain ⟨_,_,χ,ν,τ,_,_,_,_,h₁,h₂,h₃,_,_,_,_,hχ,hν,hτ,_⟩ :=
    h.two_cuts hr hp Subtype.val_injective (fun x => x.property) hu
  exact ⟨χ,b y,ν,τ,h₁,h₂,h₃,fun hi => hk' _ hi h,hχ,hν,y.property,hτ⟩

end InfinitaryCombinatorics.PCF
