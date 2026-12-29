import InfinitaryCombinatorics.MAD.SelectorTree
import InfinitaryCombinatorics.MAD.CantorAvoidance
import InfinitaryCombinatorics.Invariants.Category
import InfinitaryCombinatorics.Invariants.Groupwise

/-!
# A selector tree compatible with a continuous family of limits

First fix every point of a level. Continuity at its finitely many
centers gives a common prefix length for retaining those points.
Leaving a gap to the next free coordinate synchronizes all selectors
with the member coordinate on the entire Cantor space.
-/

namespace InfinitaryCombinatorics.MADTheory.SelectorTree
open Set Invariants

variable {C : FinSequence ℕ} {A : Set (Set ℕ)}

def word (s : Finset ℕ) (n : ℕ) := decide (n ∈ s)

@[simp] theorem word_bit (s : Finset ℕ) (n : ℕ) : word s n = true ↔ n ∈ s := by
  simp [word]

theorem word_finite (s : Finset ℕ) : word s ∈ FiniteOnes :=
  s.finite_toSet.subset fun n h => (word_bit s n).mp h

theorem word_injective : Function.Injective word := by
  intro s t eq
  ext n
  rw [← word_bit,← word_bit,eq]

private theorem threshold (T : SelectorTree C A)
    {a : (ℕ → Bool) → ℕ → Bool} (cont : Continuous a)
    (read : ∀ s, T.c s = {n | a (word s) n = true}) (k : ℕ) :
    ∃ r : ℕ, ∀ s ⊆ Finset.range k, ∀ z ∈ PiNat.cylinder (word s) r,
      a z (T.y k s) = true := by
  let L := (Finset.range k).powerset
  have step (s : L) : ∃ r, PiNat.cylinder (word s.val) r ⊆
      {z | a z (T.y k s.val) = true} := by
    have mem := (T.hit k s.val (Finset.mem_powerset.mp s.property)).1
    rw [read] at mem
    have hc : Continuous (fun x => a x (T.y k s.val)) := (continuous_apply _).comp cont
    exact Cichon.cylinder_inside ((isOpen_discrete ({true} : Set Bool)).preimage hc) mem
  choose r ok using step
  obtain ⟨b,hb⟩ := (finite_range r).bddAbove
  refine ⟨b,fun s hs z hz => ?_⟩
  let t : L := ⟨s,Finset.mem_powerset.mpr hs⟩
  exact ok t (show z ∈ PiNat.cylinder (word t.val) (r t) from
    fun i hi => hz i (hi.trans_le (hb (mem_range_self t))))

theorem thin_continuous (T : SelectorTree C A)
    {a : (ℕ → Bool) → ℕ → Bool} (cont : Continuous a)
    (read : ∀ s, T.c s = {n | a (word s) n = true}) :
    ∃ (U : SelectorTree C A) (d : (ℕ → Bool) → ℕ → Bool),
      (∀ k, U.n k ∈ range T.n) ∧ Continuous d ∧ Function.Injective d ∧
      (∀ x, d x ∈ FiniteOnes ↔ x ∈ FiniteOnes) ∧
      (∀ s, U.c s = {n | a (d (word s)) n = true}) ∧
      ∀ x k, a (d x) (U.select x k) = true := by
  choose r valid using T.threshold cont read
  obtain ⟨p,hp,_,next⟩ := thin_gaps (infinite_univ : (univ : Set ℕ).Infinite)
    (fun i => r (i + 1))
  let q (i : ℕ) := p (i + 1)
  let m (k : ℕ) := p k + 1
  have hq : StrictMono q := fun _ _ h => hp (Nat.succ_lt_succ h)
  have hm : StrictMono m := fun _ _ h => Nat.succ_lt_succ (hp h)
  let e (s : Finset ℕ) := s.image q
  have emem (s : Finset ℕ) (i : ℕ) : q i ∈ e s ↔ i ∈ s := by
    constructor
    · intro h
      obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
      exact hq.injective eq ▸ hj
    exact fun h => Finset.mem_image.mpr ⟨i,h,rfl⟩
  have ei : Function.Injective e := by
    intro s t eq
    ext i
    rw [← emem s i,← emem t i,eq]
  have sub (k : ℕ) (s) (hs : s ⊆ Finset.range k) : e s ⊆ Finset.range (m k) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hp.monotone (Finset.mem_range.mp (hs hj))))
  let U : SelectorTree C A :=
    { n := T.n ∘ m
      mono := T.mono.comp hm
      c := T.c ∘ e
      old := fun s => T.old (e s)
      inj := T.inj.comp ei
      y := fun k s => T.y (m k) (e s)
      hit := fun k s hs => T.hit _ _ (sub k s hs)
      sep := fun k s t hs ht eq => ei (T.sep _ _ _ (sub k s hs) (sub k t ht) eq) }
  obtain ⟨d,cd,inj,supp,fin⟩ := cantor_copy_on hq.injective
  refine ⟨U,d,fun k => mem_range_self (m k),cd,inj,fin,?_,?_⟩
  · intro s
    have same : d (word s) = word (e s) := by
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [word_bit]
      change i ∈ {n | d (word s) n = true} ↔ i ∈ e s
      rw [supp]
      simp only [e,mem_image,mem_ofPred,Finset.mem_image,word_bit]
    change T.c (e s) = _
    rw [same,read]
  intro x k
  refine valid (m k) _ (sub k _ (ones_subset x k)) (d x) ?_
  intro i hi
  apply Bool.eq_iff_iff.mpr
  rw [word_bit]
  change i ∈ {n | d x n = true} ↔ i ∈ e (ones x k)
  rw [supp]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact (emem _ _).mpr (mem_ones.mpr ⟨hq.lt_iff_lt.mp (hi.trans (next k)),hj⟩)
  intro h
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
  exact ⟨j,(mem_ones.mp hj).2,rfl⟩

end InfinitaryCombinatorics.MADTheory.SelectorTree
