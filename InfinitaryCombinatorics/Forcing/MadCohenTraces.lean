import InfinitaryCombinatorics.MAD.StationaryTraces
import InfinitaryCombinatorics.Forcing.CohenTight
import InfinitaryCombinatorics.Forcing.MadNames
import InfinitaryCombinatorics.Invariants.Splitting

/-!
# One fin-intersection obstruction in every finite support Cohen product

Corral–Rodrigues, arXiv:2309.03405, Theorem 8. Use ground traces instead
of listing names in the recursion. Even below a condition that forces a
new index set to be infinite, one old splitter works on the entire
condition. Apply Theorem 10's CH construction to get the same fixed
family and block sequence at every number of Cohen coordinates.
-/

namespace InfinitaryCombinatorics.Forcing.MadCohenTraces
open Set Cardinal Invariants MADTheory MADTheory.TraceTest

variable {B : Type} [CompleteBooleanAlgebra B] {P : Set B}
  {v : ℕ → B} {p : B} {C : FinSequence ℕ} {A : Set (Set ℕ)}

/-- Finite nonempty subfamilies of retained traces must have
infinite intersection. Ground members index the old family. -/
noncomputable def centeredValue (C : FinSequence ℕ) (A : Set (Set ℕ)) (v : ℕ → B) : B :=
  ⨅ F : Finset A, ⨅ _ : F.Nonempty,
    (⨅ a ∈ F, meetValue v (R0.trace C a.val))ᶜ ⊔
      meetValue v {n | ∀ a ∈ F, n ∈ R0.trace C a.val}

theorem not_centered {a b : A} (ha : p ≤ meetValue v (R0.trace C a.val))
    (hb : p ≤ meetValue v (R0.trace C b.val))
    (hd : Disjoint (R0.trace C a.val) (R0.trace C b.val)) :
    p ⊓ centeredValue C A v = ⊥ := by
  classical
  let F : Finset A := {a,b}
  have ne : F.Nonempty := ⟨a,by simp [F]⟩
  have all : p ≤ ⨅ c ∈ F, meetValue v (R0.trace C c.val) := by
    refine le_iInf fun c => le_iInf fun hc => ?_
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ha
    exact hb
  have empty : {n | ∀ c ∈ F, n ∈ R0.trace C c.val} = (∅ : Set ℕ) := by
    apply eq_empty_of_forall_notMem
    intro n hn
    exact disjoint_left.mp hd (hn a (by simp [F])) (hn b (by simp [F]))
  have h := (iInf_le (fun F : Finset A => ⨅ _ : F.Nonempty,
      (⨅ c ∈ F, meetValue v (R0.trace C c.val))ᶜ ⊔
       meetValue v {n | ∀ c ∈ F, n ∈ R0.trace C c.val}) F).trans (iInf_le _ ne)
  rw [empty,meetValue_finite finite_empty,sup_bot_eq] at h
  exact bot_unique ((inf_le_inf all h).trans inf_compl_eq_bot.le)

theorem possible_infinite (hp : p ≠ ⊥) (hv : p ≤ infiniteValue v) :
    (possiblePoints v p).Infinite := by
  intro hf
  obtain ⟨k,hk⟩ := hf.bddAbove
  obtain ⟨n,hn⟩ := compatible_piece (v := fun n => ⨆ _ : n ≥ k+1, v n)
    hp (hv.trans (iInf_le _ (k+1)))
  rw [inf_iSup_eq] at hn
  obtain ⟨h,hit⟩ := positive_join hn
  exact (Nat.not_succ_le_self k) (h.trans (hk hit))

theorem meet_below (d : DenseBasis P) {s : Set ℕ}
    (h : ∀ r ∈ P, r ≤ p → (possiblePoints v r ∩ s).Infinite) : p ≤ meetValue v s := by
  refine le_iInf fun k => (le_compl_iff_disjoint_right.mpr
    (disjoint_iff.mpr (d.detect ?_))).trans_eq (compl_compl _)
  intro r hr hl
  obtain ⟨n,⟨nz,hn⟩,kn⟩ := infinite_tail_point (h _ hr (hl.trans inf_le_left)) k
  have hu : v n ≤ ⨆ m ≥ k, (v ⊓ checkSubset _ s) m :=
    le_iSup_of_le n (le_iSup_of_le kn (le_inf le_rfl (by simp [checkSubset,hn])))
  exact nz (bot_unique ((inf_le_inf (hl.trans inf_le_right) hu).trans compl_inf_eq_bot.le))

/-- No maximality assumption, only a dense family with countably many
distinct sets of possible points for this name. -/
theorem split_below (d : DenseBasis P) (hc : (possiblePoints v '' P).Countable)
    (hp : p ≠ ⊥) (hv : p ≤ infiniteValue v) :
    ∃ S : Set ℕ, S.Infinite ∧ Sᶜ.Infinite ∧ p ≤ meetValue v S ∧ p ≤ meetValue v Sᶜ := by
  let D := possiblePoints v '' {r ∈ P | r ≤ p}
  have cnt : D.Countable := hc.mono (image_mono fun _ hr => hr.1)
  obtain ⟨r,hr,rp⟩ := d.2 _ hp
  obtain ⟨f,hf⟩ := cnt.exists_eq_range ⟨_,mem_image_of_mem _ ⟨hr,rp⟩⟩
  have hi (n) : (f n).Infinite := by
    obtain ⟨b,⟨hb,hp'⟩,he⟩ := (show f n ∈ D from hf.symm ▸ mem_range_self n)
    exact he ▸ possible_infinite (d.1 b hb) (hp'.trans hv)
  obtain ⟨S,hs⟩ := exists_simultaneous_splitter f hi
  have hit (b) (hb : b ∈ P) (hp' : b ≤ p) : R0.Splits S (possiblePoints v b) := by
    obtain ⟨n,he⟩ := (show possiblePoints v b ∈ range f by
      rw [← hf]; exact mem_image_of_mem _ ⟨hb,hp'⟩)
    exact he ▸ hs n
  exact ⟨S,(hs 0).1.mono inter_subset_right,by apply (hs 0).2.mono; exact fun _ h => h.2,
    meet_below d (fun b hb he => (hit b hb he).1),
    meet_below d (fun b hb he => (hit b hb he).2)⟩

theorem no_infinite_center (full : Full C A) (d : DenseBasis P)
    (hc : (possiblePoints v '' P).Countable) :
    infiniteValue v ⊓ centeredValue C A v = ⊥ := by
  by_cases hz : infiniteValue v = ⊥
  · rw [hz,bot_inf_eq]
  obtain ⟨S,hs,ht,h₁,h₂⟩ := split_below d hc hz le_rfl
  obtain ⟨a,ha,he⟩ := full S hs
  obtain ⟨b,hb,hf⟩ := full Sᶜ ht
  rw [← he] at h₁
  rw [← hf] at h₂
  apply not_centered (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) h₁ h₂
  change Disjoint (R0.trace C a) (R0.trace C b)
  rw [he,hf]
  exact disjoint_compl_right

open Cohen in
theorem cohen (full : Full C A) {I : Type} (v : ℕ → Completion (Poset I)) :
    infiniteValue v ⊓ centeredValue C A v = ⊥ := by
  apply no_infinite_center full cone_dense
  rw [← Set.range_comp]
  exact countable_possibilities v

/-- Every cardinality of Cohen product, with no new choice of C or A.
The old MAD assertion and the failure of centeredness apply to new names. -/
theorem cohen_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ (A : Set (Set ℕ)) (C : FinSequence ℕ), MAD A ∧ MemberTight A ∧
      ¬ R0.FinIntersecting A ∧ ∀ I : Type,
      ADNames (fun a : A => checkSubset (Completion (Cohen.Poset I)) a.val) ∧
      (∀ v : ℕ → Completion (Cohen.Poset I), InfiniteName v → (⨅ a : A, finiteOn v a.val) = ⊥) ∧
      ∀ v : ℕ → Completion (Cohen.Poset I), infiniteValue v ⊓ centeredValue C A v = ⊥ := by
  obtain ⟨f,C,_,ht,hk,_⟩ := stationary_traces_ch ch
  have full : Full C (range f) := by simpa only [image_univ] using hk univ IsClub.univ
  exact ⟨_,C,ht.tight.weaklyTight.mad,ht,full.not_fi,fun _ =>
    ⟨ground_ad ht.1.2,fun _ hv => Cohen.preserves_mad ht.tight hv,cohen full⟩⟩

end InfinitaryCombinatorics.Forcing.MadCohenTraces
