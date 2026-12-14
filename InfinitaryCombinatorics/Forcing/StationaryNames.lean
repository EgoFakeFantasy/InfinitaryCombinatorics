import InfinitaryCombinatorics.Forcing.TraceHull
import InfinitaryCombinatorics.Forcing.MasterReading

/-! Stationarity for countable subsets in the closure-function
formulation. One strengthening must work simultaneously for every
finite subset of the same ground member and every output index. -/
namespace InfinitaryCombinatorics.Forcing
open Set

variable {X P : Type} [Preorder P]

def ClosedUnder (F : Finset X → Set X) (A : Set X) : Prop :=
  ∀ s : Finset X, (s : Set X) ⊆ A → F s ⊆ A

def CountableStationary (S : Set (Set X)) : Prop :=
  (∀ A ∈ S, A.Countable) ∧ ∀ F : Finset X → Set X, (∀ s, (F s).Countable) →
    ∃ A ∈ S, ClosedUnder F A

def PreservesStationary (P X : Type) [Preorder P] : Prop :=
  ∀ S : Set (Set X), CountableStationary S →
    ∀ v : (Finset X × ℕ) → X → Completion P, PartitionName v →
      ∀ p : P, ∃ q ≤ p, ∃ A ∈ S, ∀ s : Finset X, (s : Set X) ⊆ A →
        ∀ n, cone q ≤ event (v (s,n)) (· ∈ A)

theorem ProperOnClub.preserves_stationary (proper : ProperOnClub P) :
    PreservesStationary P X := by
  classical
  intro S stat v hv p
  let D (s : Finset X) (n : ℕ) := {r : P | ∃ x, cone r ≤ v (s,n) x}
  have dense (s n) : DenseInOrder (D s n) := fun r =>
    cone_le_iSup_iff.mp (show cone r ≤ ⨆ x, v (s,n) x from le_top.trans (hv.1 _).ge) r le_rfl
  obtain ⟨C,club,get⟩ := proper
  obtain ⟨M,E,m,e,good⟩ := club.hull (fun _ => {p}) (fun _ => countable_singleton _) D
  choose val l using fun s n t (h : t ∈ D s n) => show ∃ x, cone t ≤ v (s,n) x from h
  let readAt (s u : Finset X) (n : ℕ) (r : ↥(D u n ∩ M s)) :=
    val u n r.val r.property.1
  let F (s : Finset X) := ⋃ u ∈ s.powerset, ⋃ n, range (readAt s u n)
  have small (s) : (F s).Countable := by
    refine s.powerset.finite_toSet.countable.biUnion (fun u _ => countable_iUnion fun n => ?_)
    haveI : Countable ↥(D u n ∩ M s) :=
      ((club.1 _ _ (good s).1).1.mono inter_subset_right).to_subtype
    exact countable_range _
  obtain ⟨A,ha,cl⟩ := stat.2 F small
  obtain ⟨a,mono,sub,covers⟩ := exhaust (stat.1 A ha)
  have union := club.2.2 (fun i => M (a i)) (fun i => E (a i))
    (m.comp mono) (e.comp mono) (fun i => (good (a i)).1)
  obtain ⟨q,qp,master⟩ := get _ _ union p (mem_iUnion.mpr ⟨0,(good _).2.1 rfl⟩)
  refine ⟨q,qp,A,ha,fun s hs n => ?_⟩
  obtain ⟨i,hi⟩ := covers s hs
  have mem : D s n ∈ ⋃ j, E (a j) := mem_iUnion.mpr ⟨i,e hi ((good s).2.2 n)⟩
  refine (master.cover mem (dense s n)).trans (iSup_le fun r => iSup_le fun hr => ?_)
  obtain ⟨j,hj⟩ := mem_iUnion.mp hr.2
  let k := max i j
  have incl : s ⊆ a k := hi.trans (mono (le_max_left i j))
  let t : ↥(D s n ∩ M (a k)) := ⟨r,hr.1,m (mono (le_max_right i j)) hj⟩
  have hit : readAt (a k) s n t ∈ A := cl _ (sub k) (mem_iUnion₂.mpr
    ⟨s,Finset.mem_powerset.mpr incl,mem_iUnion.mpr ⟨n,mem_range_self t⟩⟩)
  exact (l s n r hr.1).trans (le_iSup_of_le _ (le_iSup_of_le hit le_rfl))


end InfinitaryCombinatorics.Forcing
