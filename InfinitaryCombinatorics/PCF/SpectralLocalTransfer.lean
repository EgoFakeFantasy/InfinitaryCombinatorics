import InfinitaryCombinatorics.PCF.SpectralReadTable
import InfinitaryCombinatorics.PCF.SpectralPasting

/-!
# From local incidence to full nesting

Read the top characteristic cut at the true cofinality of a graph of
labels. Its code recovers the local equivalence class at almost every
label on that graph. The previously chosen diagonal bound rules out a
strict drop of true cofinality.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {G : X → Set I} {δ ν : Cardinal.{u}}

/-- Omission of a cofinality transfers to almost every label
in a representation of that cofinality on the original domain. -/
theorem spectral_omission (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {U : Ideal I} (hu : U.IsUltrafilterDual) {d : I → Cardinal.{u}}
    (hw : ∀ i, Possible a (d i)) (hc : HasTrueCofinality (frame d U) (length ν))
    {S : Set I} (miss : ¬ OnSupport a S ν) :
    U.Eventually fun i => ¬ OnSupport a S (d i) := by
  classical
  have step (i : I) : ∃ D : Ideal I, D.IsUltrafilterDual ∧
      HasTrueCofinality (frame a D) (length (d i)) ∧
      (OnSupport a S (d i) → ¬ D.Small (· ∈ S)) := by
    by_cases h : OnSupport a S (d i)
    · obtain ⟨D,hD,hn,ht⟩ := h
      exact ⟨D,hD,ht,fun _ => hn⟩
    obtain ⟨_,D,hD,ht⟩ := hw i
    exact ⟨D,hD,ht,fun ht' => (h ht').elim⟩
  choose D hD ht avoid using step
  have hd : (U.fubini D).Small (· ∈ S) := by_contra fun hn => miss
    ⟨_,hu.fubini D hD,hn,fubini_tcf hr hp D hD ht hu hc⟩
  exact U.subset_small hd fun i h => avoid i (not_not.mp h)

/-- All labels of a full enumeration are treated at once. -/
theorem LightIncidence.transfer (sp : LightIncidence a G)
    (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hi : #I < δ) (hp : ∀ i, δ < a i)
    (hb : ∀ x, Possible a (b x)) (hall : ∀ ν, Possible a ν → ν ∈ range b)
    (hg : ∀ x, Generates a (b x) (G x)) :
    ∃ B, (∀ x, Generates a (b x) (B x)) ∧ SpectralTransfer a b B := by
  classical
  have prog i := hi.trans (hp i)
  let J x := (belowIdeal a (b x)).localize (· ∈ (G x))
  choose R eq congr using fun x => spectral_selector a (J x)
  obtain ⟨e,read⟩ := sp.read hr hd hi hp hb hg
  choose F bound using fun x z => sp.bound hr (fun y => R y (e x z))
  obtain ⟨g,diag⟩ := sp.diagonal hr prog hb hg F
  obtain ⟨c,high,code⟩ := read g
  let B (x) := {i ∈ G x | g i < R x c i}
  refine ⟨B,?_,?_⟩
  · intro x
    refine (hg x).replace (T := B x) ?_
      ((belowIdeal a _).subset_small (hg x).small (fun i (h : i ∈ B x) => h.1))
    apply (belowIdeal a _).subset_small (eq x c)
    intro i h
    exact ⟨fun he => h.2 ⟨h.1,(high i).trans_eq he.symm⟩,h.1⟩
  intro U p η τ hu ha ht he
  by_contra! bad
  obtain ⟨η',hη,h₀⟩ := ultra_tcf_indexed hr hu
  obtain rfl := unique_tcf _ ha h₀
  obtain ⟨τ',hτ,h₁⟩ := ultra_tcf_indexed (fun i => (hb (p i)).1) hu
  obtain rfl := unique_tcf _ ht h₁
  obtain ⟨y,rfl⟩ := hall _ ⟨hη,U,hu,ha⟩
  have hw : ∀ i, Possible a ((b ∘ p) i) := fun i => hb (p i)
  obtain ⟨x,rfl⟩ := hall _ (possible_of_possible hr prog hw ⟨hτ,U,hu,ht⟩)
  obtain ⟨z,hz⟩ := code x
  let D := {i | e x z i ≠ c i}
  have ho : ¬ OnSupport a D (b x) := fun h =>
    (support_test hr prog (hg x)).mp h hz
  have ev := spectral_omission hr prog hu hw ht ho
  apply hu.isProper.not_eventually_of_forall_not _
    (U.eventually_and (U.eventually_and he ev) (diag x y bad z U hu ha))
  intro i h
  have agree : (J (p i)).Eventually (fun j => e x z j = c j) :=
    by_contra fun hn => h.1.2 ((support_test hr prog (hg (p i))).mpr hn)
  have step := bound x z (p i) i h.1.1.1
  rw [congr (p i) _ _ agree] at step
  exact (h.1.1.2.trans step).not_ge h.2.le

end InfinitaryCombinatorics.PCF
