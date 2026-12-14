import InfinitaryCombinatorics.MAD.BorelMED

/-! Unique closed witnesses for Borel sets in Baire space.

The auxiliary fact behind the closed lift in Schrittesser,
arXiv:1703.01806, §4. We prove the ordinary topological version by
closing the *two-sided* witness property under countable Boolean
operations, starting from clopen cylinders. -/
namespace InfinitaryCombinatorics.MADTheory.BorelMED
open Set

/-- A closed relation with singleton fibres exactly on the given set. -/
def ClosedWitness (s : Set Seq) : Prop :=
  ∃ R : Set (Seq × Seq), IsClosed R ∧ (∀ x, x ∈ s ↔ ∃ y, (x,y) ∈ R) ∧
    ∀ x y z, (x,y) ∈ R → (x,z) ∈ R → y = z

namespace ClosedWitness

theorem of_closed {s : Set Seq} (h : IsClosed s) : ClosedWitness s := by
  refine ⟨s ×ˢ {0}, h.prod isClosed_singleton, ?_, ?_⟩
  · exact fun x => ⟨fun hx => ⟨0,hx,rfl⟩, fun ⟨_,hx,_⟩ => hx⟩
  · intro x y z hy hz
    exact (show y = 0 from hy.2).trans (show z = 0 from hz.2).symm

private def view (n : ℕ) (y : Seq) : Seq := fun m => y (Nat.pair n m)

theorem iInter {s : ℕ → Set Seq} (h : ∀ n, ClosedWitness (s n)) :
    ClosedWitness (⋂ n, s n) := by
  choose R hc hm hu using h
  refine ⟨⋂ n, (fun p : Seq × Seq => (p.1,view n p.2)) ⁻¹' R n, ?_, ?_, ?_⟩
  · exact isClosed_iInter fun n => (hc n).preimage (by unfold view; fun_prop)
  · intro x
    constructor
    · intro hx
      choose f hf using fun n => (hm n x).mp (mem_iInter.mp hx n)
      let y : Seq := fun k => f (Nat.unpair k).1 (Nat.unpair k).2
      refine ⟨y, mem_iInter.mpr fun n => ?_⟩
      have e : view n y = f n := by funext m; simp [view,y]
      change (x,view n y) ∈ R n
      exact e.symm ▸ hf n
    · rintro ⟨y,hy⟩
      exact mem_iInter.mpr fun n => (hm n x).mpr ⟨_,mem_iInter.mp hy n⟩
  · intro x y z hy hz
    have e (n) : view n y = view n z :=
      hu n x _ _ (mem_iInter.mp hy n) (mem_iInter.mp hz n)
    funext k
    simpa only [view,Nat.pair_unpair] using
      congrFun (e (Nat.unpair k).1) (Nat.unpair k).2

private def tail (y : Seq) : Seq := fun k => y (k+1)

theorem disjoint_iUnion {s : ℕ → Set Seq} (h : ∀ n, ClosedWitness (s n))
    (dis : ∀ i j x, x ∈ s i → x ∈ s j → i = j) : ClosedWitness (⋃ n, s n) := by
  choose R hc hm hu using h
  let Q : Set (Seq × Seq) := ⋂ n, {p : Seq × Seq | p.2 0 ≠ n} ∪
    (fun p : Seq × Seq => (p.1,tail p.2)) ⁻¹' R n
  have spec (x y : Seq) : (x,y) ∈ Q ↔ (x,tail y) ∈ R (y 0) := by
    refine ⟨fun hQ => (mem_iInter.mp hQ (y 0)).resolve_left (fun e => e rfl), ?_⟩
    intro hR
    refine mem_iInter.mpr fun n => or_iff_not_imp_left.mpr fun hn => ?_
    obtain rfl : y 0 = n := not_not.mp hn
    exact hR
  refine ⟨Q, ?_, ?_, ?_⟩
  · refine isClosed_iInter fun n => IsClosed.union ?_
      ((hc n).preimage (by unfold tail; fun_prop))
    exact (isClosed_discrete {m : ℕ | m ≠ n}).preimage
      (show Continuous (fun p : Seq × Seq => p.2 0) by fun_prop)
  · intro x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      obtain ⟨y,hy⟩ := (hm n x).mp hn
      exact ⟨fun k => Nat.casesOn k n y, (spec _ _).mpr hy⟩
    · rintro ⟨y,hy⟩
      exact mem_iUnion.mpr ⟨y 0,(hm _ _).mpr ⟨_,(spec _ _).mp hy⟩⟩
  · intro x y z hy hz
    have h₁ := (spec _ _).mp hy
    have h₂ := (spec _ _).mp hz
    have e : y 0 = z 0 := dis _ _ x ((hm _ _).mpr ⟨_,h₁⟩) ((hm _ _).mpr ⟨_,h₂⟩)
    rw [← e] at h₂
    funext k
    cases k with
    | zero => exact e
    | succ j => exact congrFun (hu _ _ _ _ h₁ h₂) j

/-- Code the *first* successful index; coding any successful index
would lose the uniqueness needed for eventual difference. -/
theorem iUnion {s : ℕ → Set Seq} (h : ∀ n, ClosedWitness (s n) ∧ ClosedWitness (s n)ᶜ) :
    ClosedWitness (⋃ n, s n) := by
  classical
  let t (n : ℕ) := ⋂ j : ℕ, if j < n then (s j)ᶜ else s n
  have ht (n : ℕ) (x : Seq) : x ∈ t n ↔ x ∈ s n ∧ ∀ j < n, x ∉ s j := by
    constructor
    · intro hx
      refine ⟨by simpa using mem_iInter.mp hx n,fun j hj => ?_⟩
      simpa [hj] using mem_iInter.mp hx j
    · rintro ⟨hx,hm⟩
      refine mem_iInter.mpr fun j => ?_
      split
      · exact hm j ‹_›
      · exact hx
  have e : (⋃ n, s n) = ⋃ n, t n := by
    ext x
    simp only [mem_iUnion,ht]
    exact ⟨fun hx => ⟨Nat.find hx, Nat.find_spec hx, fun _ hj => Nat.find_min hx hj⟩,
      fun ⟨n,hn,_⟩ => ⟨n,hn⟩⟩
  rw [e]
  refine disjoint_iUnion (fun n => iInter fun j => ?_) ?_
  · split
    · exact (h j).2
    · exact (h n).1
  · intro i j x hi hj
    obtain ⟨hi,ni⟩ := (ht _ _).mp hi
    obtain ⟨hj,nj⟩ := (ht _ _).mp hj
    exact le_antisymm (le_of_not_gt fun e => ni _ e hj) (le_of_not_gt fun e => nj _ e hi)

private abbrev witnessSpace : MeasurableSpace Seq where
  MeasurableSet' s := ClosedWitness s ∧ ClosedWitness sᶜ
  measurableSet_empty := ⟨of_closed isClosed_empty,of_closed (by simp)⟩
  measurableSet_compl _ h := ⟨h.2,by simpa using h.1⟩
  measurableSet_iUnion _ h := ⟨iUnion h,by rw [compl_iUnion]; exact iInter fun n => (h n).2⟩

theorem of_borel {s : Set Seq} (hs : MeasurableSet s) : ClosedWitness s := by
  have le : (inferInstance : MeasurableSpace Seq) ≤ witnessSpace := by
    change (⨆ n : ℕ, MeasurableSpace.comap (fun f : Seq => f n)
      (inferInstance : MeasurableSpace ℕ)) ≤ witnessSpace
    refine iSup_le fun n => ?_
    rintro t ⟨u,_,rfl⟩
    have hc : Continuous (fun f : Seq => f n) := continuous_apply _
    exact ⟨of_closed ((isClosed_discrete u).preimage hc),
      of_closed ((isClosed_discrete uᶜ).preimage hc)⟩
  exact (le s hs).1

end ClosedWitness
end InfinitaryCombinatorics.MADTheory.BorelMED
