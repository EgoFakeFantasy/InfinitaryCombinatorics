import InfinitaryCombinatorics.Forcing.CohenLocalization
import InfinitaryCombinatorics.Forcing.RandomAvoidance
import InfinitaryCombinatorics.Forcing.RandomCounting
import InfinitaryCombinatorics.Forcing.TailEscape
import InfinitaryCombinatorics.Forcing.TailFamilies

/-! Exact values for eventual difference, localization and
anti-localization in the random product. Positive widths are needed
for the singleton slaloms in the diagonal escape. Capturing countable
families uses widths tending to infinity. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random.Product
open MeasureTheory MeasurableSpace ProbabilityTheory Cichon
open scoped ENNReal

variable {I : Type}

theorem avoidance_values {D : ℕ → Type} [∀ n, Countable (D n)] [∀ n, Nonempty (D n)]
    {h : ℕ → ℕ} (F : ∀ n, D n → Finset ℕ) (width : ∀ n a, (F n a).card ≤ h n)
    (pick : ∀ n, ℕ → D n) (hit : ∀ n b, b ∈ F n (pick n b))
    (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue PartitionName PartitionName
      (tailValue (B := Algebra I) (fun n a b => b ∉ F n a)) #I ∧
    DominatingValue PartitionName PartitionName
      (tailValue (B := Algebra I) (fun n a b => b ∉ F n a)) ℵ₁ := by
  let R (n : ℕ) (a : D n) (b : ℕ) := b ∉ F n a
  have bad (n b) : ¬ R n (pick n b) b := fun e => e (hit n b)
  obtain ⟨w,hw,few⟩ := avoidance (I := I) F width
  have cnt := count_sequences (size (aleph0_lt_aleph_one.le.trans big) pow) pow
  obtain ⟨S,sz,escape⟩ := Cohen.one_outside big
  refine ⟨⟨⟨{v | PartitionName v},(mk_set_le _).trans (count_partition_space cnt pow),
    fun _ h => h,?_⟩,?_⟩,
    ⟨⟨w '' S,mk_image_le.trans sz,?_,?_⟩,fun _ small => small_escape pick bad small⟩⟩
  · intro u hu
    obtain ⟨v,hv,miss⟩ := tail_escape pick bad (fun _ => u) (fun _ => hu)
    exact bot_unique ((iInf_le_of_le v (iInf_le _ hv)).trans_eq (miss 0))
  · intro J small f hf
    obtain ⟨i,hi⟩ := Cohen.outside big small _ (fun j => few _ (hf j))
    exact ⟨_,hw i,fun j => Classical.byContradiction (hi j)⟩
  · rintro _ ⟨i,_,rfl⟩
    exact hw i
  intro v hv
  obtain ⟨i,hi,out⟩ := escape _ (few v hv)
  have eq : tailValue R v (w i) = ⊤ := Classical.byContradiction out
  exact top_unique (le_iSup_of_le (w i) (le_iSup_of_le (mem_image_of_mem w hi) eq.ge))

theorem ed_values (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue PartitionName PartitionName (tailValue (B := Algebra I) different) #I ∧
    DominatingValue PartitionName PartitionName (tailValue (B := Algebra I) different) ℵ₁ := by
  have e : different = fun (_ a b : ℕ) => b ∉ ({a} : Finset ℕ) := by
    funext n a b
    simp [different,ne_comm]
  rw [e]
  exact avoidance_values (h := fun _ => 1) (fun _ a => {a}) (by simp)
    (fun _ => id) (by simp) big pow

theorem anti_localization_values {h : ℕ → ℕ} (pos : ∀ n, 0 < h n)
    (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue PartitionName PartitionName (tailValue (B := Algebra I) (avoided h)) #I ∧
    DominatingValue PartitionName PartitionName (tailValue (B := Algebra I) (avoided h)) ℵ₁ := by
  let pick (n b : ℕ) : NatSlot h n := ⟨{b},by rw [Finset.card_singleton]; exact pos n⟩
  letI (n : ℕ) : Nonempty (NatSlot h n) := ⟨pick n 0⟩
  exact avoidance_values (h := h) (fun n (s : NatSlot h n) => s.val) (fun _ s => s.property)
    pick (fun _ _ => Finset.mem_singleton_self _) big pow

theorem localization_family (I : Type) (h : ℕ → ℕ) :
    ∃ w : I → ℕ → ℕ → Algebra I, (∀ i, PartitionName (w i)) ∧
      ∀ v, PartitionName v → {i | tailValue (caught h) (w i) v ≠ ⊥}.Countable := by
  obtain ⟨w,hw,few⟩ := avoidance (I := I) (h := h)
    (fun n (s : NatSlot h n) => s.val) (fun _ s => s.property)
  have miss (v : ∀ n, NatSlot h n → Algebra I) (hv : PartitionName v) :
      {i | tailValue (caught h) (w i) v ≠ ⊥}.Countable := by
    apply (few v hv).mono
    intro i hi hit
    exact hi (tail_opposite hv (hw i) (fun _ _ _ outside => outside) hit)
  exact ⟨w,hw,miss⟩

theorem localization_values {h : ℕ → ℕ} (grow : ∀ i, ∃ k, ∀ n ≥ k, i < h n)
    (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    BoundingValue PartitionName PartitionName (tailValue (B := Algebra I) (caught h)) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (tailValue (B := Algebra I) (caught h)) #I := by
  obtain ⟨w,hw,miss⟩ := localization_family I h
  have fit : Fits (caught h) h := fun _ A l => ⟨⟨A,l⟩,fun _ ha => ha⟩
  exact ⟨tail_unbounded_family fit grow w hw miss big,
    tail_dominating_of_family fit grow w hw miss big pow
      (count_sequences (size (aleph0_lt_aleph_one.le.trans big) pow) pow)⟩

end Random.Product

end InfinitaryCombinatorics.Forcing
