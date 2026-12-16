import InfinitaryCombinatorics.PCF.SpectralPasting
import InfinitaryCombinatorics.PCF.SpectralTests

/-!
# Pasting the responses to spectral tests

Use the system already found on a prefix for one side. On the
complementary product only the labels which actually occur there have
to be controlled. An unsplit test remains effective on this product,
even if the original test and the product have different spectra.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {S T : Set I} {κ : Cardinal.{u}}

/-- Extending arbitrary generators on the complementary piece. An
ambient support is used to determine which rows are tested. -/
theorem HasSpectralSystem.add_rows (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hs : HasSpectralSystem (fun i : S => a i.val))
    {B : {ν // Possible (fun i : (Sᶜ : Set I) => a i.val) ν} → Set (↥(Sᶜ : Set I))}
    (hg : ∀ x, Generates (fun i : (Sᶜ : Set I) => a i.val) x.val (B x)) :
    ∃ C : Cardinal.{u} → Set I, (∀ ν, Generates a ν (C ν)) ∧
      ∀ (W : Set I) τ, (belowIdeal a τ).Small (· ∈ W) → ∀ Λ : Set Cardinal.{u},
        (belowIdeal (fun i : (Sᶜ : Set I) => a i.val) τ).Small
          (· ∈ {j | ∃ x : {ν // Possible (fun i : (Sᶜ : Set I) => a i.val) ν}, x.val ∈ Λ ∧ OnSupport a W x.val ∧ j ∈ B x}) →
        (belowIdeal a τ).Small (· ∈ {i | ∃ ν ∈ Λ, OnSupport a W ν ∧ i ∈ C ν}) := by
  classical
  obtain ⟨A,ha,hs',hx⟩ := HasSpectralSystem.extend_rows hr hp hs
  let d (i : (Sᶜ : Set I)) := a i.val
  let p : (↥(Sᶜ : Set I)) → I := Subtype.val
  let D (ν) := if h : Possible d ν then B ⟨ν,h⟩ else ∅
  have gen (ν) : Generates d ν (D ν) := by
    by_cases h : Possible d ν
    · rw [show D ν = _ from dif_pos h]
      exact hg ⟨ν,h⟩
    rw [show D ν = ∅ from dif_neg h]
    intro W
    rw [no_jump_indexed (a := d) (fun i => hr i.val) h,diff_empty]
  have eq (τ) := below_image_iff (τ := τ) p hr
    (fun i => (mk_set_le (Sᶜ : Set I)).trans_lt (hp i.val))
  refine ⟨fun ν => A ν ∪ (p '' D ν),?_,?_⟩
  · intro ν W
    constructor
    · intro hw
      have pre := (eq _ (p ⁻¹' W)).mp
        ((belowIdeal a _).subset_small hw (image_preimage_subset p W))
      have small := (eq ν _).mpr ((gen ν _).mp pre)
      apply (belowIdeal a _).subset_small ((belowIdeal a _).union_small (hs' _ (· ∈ W) hw) small)
      rintro i ⟨hi,hn⟩
      by_cases h : i ∈ S
      · exact Or.inl ⟨⟨hi,h⟩,fun hi' => hn (Or.inl hi')⟩
      exact Or.inr ⟨⟨i,h⟩,⟨hi,fun h' => hn (Or.inr ⟨⟨i,h⟩,h',rfl⟩)⟩,rfl⟩
    intro hw
    have hd := (eq _ _).mpr (gen ν).small
    apply (belowIdeal a _).subset_small ((belowIdeal a _).union_small
      (below_mono a (Order.le_succ _) _ hw) ((belowIdeal a _).union_small (ha ν) hd))
    exact fun i hi => or_iff_not_imp_right.mpr fun hn => ⟨hi,hn⟩
  intro W τ hw Λ h
  apply (belowIdeal a _).subset_small
    ((belowIdeal a _).union_small (hx _ _ hw) ((eq _ _).mpr h))
  rintro i ⟨ν,hν,hsup,hrow⟩
  rcases hrow with hrow | ⟨j,hj,rfl⟩
  · exact Or.inl ⟨ν,hsup,hrow⟩
  by_cases he : Possible d ν
  · rw [show D ν = _ from dif_pos he] at hj
    exact Or.inr ⟨j,⟨⟨ν,he⟩,hν,hsup,hj⟩,rfl⟩
  rw [show D ν = ∅ from dif_neg he] at hj
  exact hj.elim

/-- An unsplit test supports the entire spectral intersection on
every restricted product. -/
theorem UnsplitSpectrum.test_restrict (h : UnsplitSpectrum a T)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) {ν : Cardinal.{u}} (hv : OnSupport a T ν)
    (hv' : Possible (fun i : S => a i.val) ν) :
    OnSupport (fun i : S => a i.val) (Subtype.val ⁻¹' T) ν := by
  obtain ⟨U,hu,hn,hc⟩ := (possible_restrict_iff hr S).mp hv'
  have he : U.Eventually (· ∈ T) := by_contra fun ht => h ν hv ⟨U,hu,ht,hc⟩
  have hi : OnSupport a (S ∩ T) ν :=
    ⟨U,hu,fun ht => hu.not_small_and_compl_small _ ⟨ht,
      U.eventually_and ((hu.small_or_compl_small _).resolve_left hn) he⟩,hc⟩
  apply (onSupport_image_local (b := a) (τ := ν) Subtype.val hr (Subtype.val ⁻¹' T)
    (fun i _ => (mk_set_le _).trans_lt ((mk_set_le S).trans_lt (hp i.val)))).mp
  exact hi.mono fun i hi => ⟨⟨i,hi.1⟩,hi.2,rfl⟩

end InfinitaryCombinatorics.PCF
