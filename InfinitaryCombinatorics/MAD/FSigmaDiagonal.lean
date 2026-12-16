import InfinitaryCombinatorics.MAD.Laflamme
import Mathlib.Topology.Compactness.Compact

/-!
# Countable positive-set decisions for Fσ ideals

The compact-slice argument used in the Laflamme/non-⁺-Ramsey construction
(Guzmán, *There is a ⁺-Ramsey MAD family*, Lemma 30 and Proposition 31).
We work with arbitrary closed covers in Cantor space; no choice of a
submeasure or downward closed presentation of each slice is required.
-/
namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal PcfProject.Ideal

variable {J : SetIdeal ℕ}

namespace FSigma

/-- Positive sets can be detected by countably many tests, each of
which asks for some finite subset from a prescribed family. -/
theorem blockers (h : FSigma J) :
    ∃ F : ℕ → Set (Finset ℕ), ∀ s : Set ℕ,
      Positive J s ↔ ∀ n, ∃ t ∈ F n, (t : Set ℕ) ⊆ s := by
  classical
  obtain ⟨C,hc,he⟩ := h
  let U (i : ℕ) := {x : ℕ → Bool | x i ≠ true}
  have ho (i : ℕ) : IsOpen (U i) :=
    (isClosed_singleton (x := true)).isOpen_compl.preimage
      (continuous_apply (A := fun _ : ℕ => Bool) i)
  let F (n : ℕ) := {t : Finset ℕ | C n ⊆ ⋃ i ∈ (t : Set ℕ), U i}
  refine ⟨F,fun s => ⟨fun hs n => ?_,fun hf hsmall => ?_⟩⟩
  · have cover : C n ⊆ ⋃ i ∈ s, U i := by
      intro x hx
      by_contra hn
      have small : x ∈ codes J := he.symm ▸ (mem_iUnion.mpr ⟨n,hx⟩ : x ∈ ⋃ n, C n)
      refine hs (J.subset_small small fun i hi => ?_)
      by_contra hne
      exact hn (mem_iUnion₂.mpr ⟨i,hi,hne⟩)
    obtain ⟨t,ht,htf,hcov⟩ := (hc n).isCompact.elim_finite_subcover_image
      (fun i _ => ho i) cover
    exact ⟨htf.toFinset,by change C n ⊆ _; rwa [Finite.coe_toFinset],
      by rwa [Finite.coe_toFinset]⟩
  · let x := fun i => decide (i ∈ s)
    have hx : x ∈ codes J := by
      change J.Small (fun i => decide (i ∈ s) = true)
      simpa using hsmall
    rw [he] at hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    obtain ⟨t,ht,hsub⟩ := hf n
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (ht hn)
    exact hx (decide_eq_true (hsub hi))

/-- At most continuum many ideals, not just a continuum-sized
preassigned list of submeasures. -/
theorem card_le : #{J : SetIdeal ℕ | FSigma J} ≤ 𝔠 := by
  classical
  let D := {J : SetIdeal ℕ | FSigma J}
  choose F hF using fun J : D => blockers J.property
  have hi : Function.Injective F := by
    intro I J e
    apply Subtype.ext
    apply PcfProject.Ideal.ext
    intro s
    have h : Positive I.val {n | s n} ↔ Positive J.val {n | s n} := by
      rw [hF,hF,e]
    exact not_iff_not.mp h
  refine (mk_le_of_injective hi).trans ?_
  simp only [mk_arrow,mk_set,mk_nat,lift_id,mk_finset_of_infinite,
    two_power_aleph0,continuum_power_aleph0]
  exact le_rfl

/-- A positive pseudointersection for any sequence of dual-large sets
of any extending proper ideal. -/
theorem diagonal (h : FSigma J) {K : SetIdeal ℕ} (hk : K.IsProper)
    (hjk : PcfProject.Ideal.Le J K) (T : ℕ → Set ℕ) (ht : ∀ i, T i ∈ dual K) :
    ∃ s : Set ℕ, Positive J s ∧ ∀ i, (s \ T i).Finite := by
  classical
  obtain ⟨F,hF⟩ := h.blockers
  let D (n : ℕ) := {m | ∀ i < n, m ∈ T i}
  have hd (n : ℕ) : D n ∈ dual K :=
    (Filter.eventually_all_finite (finite_Iio n)).2 (fun i _ => ht i)
  have hp (n : ℕ) : Positive J (D n) := by
    intro hs
    haveI : (dual K).NeBot := (dual_neBot_iff K).mpr hk
    exact (Filter.nonempty_of_mem (Filter.inter_mem (hd n)
      (show (D n)ᶜ ∈ dual K by rw [mem_dual,compl_compl]; exact hjk _ hs))).ne_empty
      (inter_compl_self _)
  choose t ht he using fun n => (hF (D n)).mp (hp n) n
  refine ⟨⋃ n, (t n : Set ℕ),(hF _).mpr (fun n => ⟨_,ht n,subset_iUnion (fun i => (t i : Set ℕ)) n⟩),fun i => ?_⟩
  apply ((finite_Iic i).biUnion (fun n _ => (t n).finite_toSet)).subset
  rintro m ⟨hm,hn⟩
  obtain ⟨n,hs⟩ := mem_iUnion.mp hm
  exact mem_iUnion₂.mpr ⟨n,le_of_not_gt (fun hi => hn (he n hs i hi)),hs⟩

/-- Simultaneously decide countably many arbitrary sets modulo
finite, stay positive, and avoid countably many prescribed small sets. -/
theorem decide_avoiding (h : FSigma J) (hj : J.IsProper) (D : ℕ → Set ℕ)
    {A : Set (Set ℕ)} (ha : A.Countable) (hs : SmallFamily J A) :
    ∃ s : Set ℕ, Positive J s ∧ (∀ a ∈ A, (s ∩ a).Finite) ∧
      ∀ i, (s \ D i).Finite ∨ (s ∩ D i).Finite := by
  classical
  obtain ⟨K,hk,hjk⟩ := PcfProject.exists_ultrafilterDual_ideal_extending J hj
  let V (i) := if K.Small (· ∈ D i) then (D i)ᶜ else D i
  have hv (i) : V i ∈ dual K := by
    unfold V
    split
    · rw [mem_dual,compl_compl]
      assumption
    · exact (hk.small_or_compl_small _).resolve_left (by assumption)
  letI := ha.to_subtype
  obtain ⟨e,he⟩ := Countable.exists_injective_nat A
  let W := Function.extend e (fun a : A => a.valᶜ) (fun _ => univ)
  have hw (i) : W i ∈ dual K := by
    by_cases h : ∃ a : A, e a = i
    · obtain ⟨a,rfl⟩ := h
      unfold W
      rw [he.extend_apply,mem_dual,compl_compl]
      exact hjk _ (hs _ a.property)
    · rw [show W i = Set.univ from Function.extend_apply' _ _ _ h]
      exact Filter.univ_mem
  obtain ⟨s,hp,ht⟩ := h.diagonal hk.1 hjk (fun i => V i ∩ W i)
    (fun i => Filter.inter_mem (hv i) (hw i))
  have left (i) : (s \ V i).Finite := (ht i).subset fun _ hm =>
    ⟨hm.1,fun h' => hm.2 h'.1⟩
  refine ⟨s,hp,?_,fun i => ?_⟩
  · intro a hm
    let b : A := ⟨a,hm⟩
    have hw' : W (e b) = aᶜ := he.extend_apply _ _ _
    apply (ht (e b)).subset
    rintro m ⟨hx,hy⟩
    exact ⟨hx,fun h' => (show m ∈ aᶜ by rw [← hw']; exact h'.2) hy⟩
  · specialize left i
    unfold V at left
    split at left
    · exact Or.inr (by simpa using left)
    · exact Or.inl left

end FSigma
end InfinitaryCombinatorics.SetIdeal
