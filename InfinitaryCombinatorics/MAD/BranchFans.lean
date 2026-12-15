import InfinitaryCombinatorics.MAD.PlusTree
import InfinitaryCombinatorics.MAD.PositiveDiagonal
import InfinitaryCombinatorics.MAD.Bookkeeping

/-!
# Baire branches and positive fans

The obstruction to ⁺-Ramsey used in O. Guzmán, *There is a ⁺-Ramsey MAD
family*, Proposition 31.  As elsewhere in the library the newest entry
is at the head of the list. Infinitely many disjoint old members inside a
fan ensure that its ideal positivity persists under every AD extension.
-/
namespace InfinitaryCombinatorics.MADTheory.BranchFans
open Set Cardinal Forcing.MadMiller

noncomputable def enc : List ℕ ≃ ℕ := Denumerable.eqv (List ℕ)

/-- Principal cone at an address. -/
def cone (s : List ℕ) : Set ℕ := {i | s <:+ enc.symm i}

/-- All finite initial segments, including the empty one. -/
noncomputable def ray (x : ℕ → ℕ) := range (fun n => enc (path x n))

noncomputable def branches := range ray

noncomputable def fan (s : List ℕ) (k : ℕ) := range (fun n => enc (Nat.pair k n :: s))

noncomputable def seed := range (fun z : List ℕ × ℕ => fan z.1 z.2)

theorem ray_infinite (x : ℕ → ℕ) : (ray x).Infinite := by
  apply infinite_range_of_injective
  intro i j e
  simpa only [path_length] using congrArg List.length (enc.injective e)

theorem ray_cone (x : ℕ → ℕ) (n : ℕ) :
    (ray x \ cone (path x n)).Finite := by
  refine ((finite_Iio n).image (fun m => enc (path x m))).subset ?_
  rintro _ ⟨⟨m,rfl⟩,h⟩
  refine ⟨m,mem_Iio.mpr (lt_of_not_ge (fun e => h ?_)),rfl⟩
  change path x n <:+ enc.symm (enc _)
  rw [Equiv.symm_apply_apply]
  exact path_mono _ e

theorem same_ray {x y : ℕ → ℕ} (h : ∀ n,
    (cone (path x n) ∩ cone (path y n)).Nonempty) : x = y := by
  funext n
  obtain ⟨i,hi,hj⟩ := h (n+1)
  have e : (path x (n+1)).length = (path y (n+1)).length := by rw [path_length,path_length]
  have a : path x (n+1) = path y (n+1) := by
    rcases List.suffix_or_suffix_of_suffix (show path x (n+1) <:+ enc.symm i from hi)
      (show path y (n+1) <:+ enc.symm i from hj) with l | l
    · exact l.eq_of_length e
    exact (l.eq_of_length e.symm).symm
  exact (List.cons.inj (show x n :: path x n = y n :: path y n from a)).1

private theorem common_point {A B C : Set ℕ} (ha : A.Infinite)
    (hb : (A \ B).Finite) (hc : (A \ C).Finite) : (B ∩ C).Nonempty := by
  obtain ⟨x,hx,hn⟩ := ha.exists_notMem_finite (hb.union hc)
  exact ⟨x,Classical.byContradiction fun h => hn (Or.inl ⟨hx,h⟩),
    Classical.byContradiction fun h => hn (Or.inr ⟨hx,h⟩)⟩

theorem branches_ad : ADFamily branches := by
  constructor
  · rintro _ ⟨x,rfl⟩
    exact ray_infinite x
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ne
  by_contra hi
  refine ne (congrArg ray (same_ray fun n => common_point hi ?_ ?_))
  · exact (ray_cone x n).subset fun _ h => ⟨h.1.1,h.2⟩
  · exact (ray_cone y n).subset fun _ h => ⟨h.1.2,h.2⟩

/-- An infinite trace of a set which decides every cone pins down a
single path. This replaces the detour through the ideal of finite π. -/
theorem unique_trace {s : Set ℕ}
    (hd : ∀ u, (s \ cone u).Finite ∨ (s ∩ cone u).Finite)
    {x y : ℕ → ℕ} (hx : (s ∩ ray x).Infinite) (hy : (s ∩ ray y).Infinite) :
    x = y := by
  have le {z} (hz : (s ∩ ray z).Infinite) (n : ℕ) :
      (s \ cone (path z n)).Finite := by
    apply (hd _).resolve_right
    intro hf
    have hp := hz.diff (ray_cone z n)
    apply hp
    apply hf.subset
    exact fun i h => ⟨h.1.1,Classical.byContradiction fun e => h.2 ⟨h.1.2,e⟩⟩
  exact same_ray fun n => common_point (hx.mono inter_subset_left) (le hx n) (le hy n)

theorem fan_infinite (s : List ℕ) (k : ℕ) : (fan s k).Infinite := by
  apply infinite_range_of_injective
  intro i j e
  exact (Nat.pair_eq_pair.mp (List.cons.inj (enc.injective e)).1).2

theorem fan_disjoint {s t : List ℕ} {k j : ℕ}
    (h : (fan s k ∩ fan t j).Nonempty) : s = t ∧ k = j := by
  obtain ⟨_,⟨i,rfl⟩,l,e⟩ := h
  obtain ⟨he,hs⟩ := List.cons.inj (enc.injective e)
  exact ⟨hs.symm,(Nat.pair_eq_pair.mp he).1.symm⟩

theorem fan_injective (s : List ℕ) : Function.Injective (fan s) := by
  intro i j e
  apply (fan_disjoint (s := s) (t := s) (k := i) (j := j) ?_).2
  rw [e,inter_self]
  exact (fan_infinite s _).nonempty

theorem seed_ad : R0.AlmostDisjoint seed := by
  refine ⟨(infinite_range_of_injective (fan_injective [])).mono ?_,?_,?_⟩
  · rintro _ ⟨k,rfl⟩
    exact ⟨([],k),rfl⟩
  · rintro _ ⟨⟨s,k⟩,rfl⟩
    exact fan_infinite s k
  · rintro _ ⟨⟨s,k⟩,rfl⟩ _ ⟨⟨t,j⟩,rfl⟩ ne
    by_contra hi
    obtain ⟨rfl,rfl⟩ := fan_disjoint (show (fan s k ∩ fan t j).Infinite from hi).nonempty
    exact ne rfl

theorem seed_orthogonal {a : Set ℕ} (ha : a ∈ seed) : a ∈ Orthogonal branches := by
  obtain ⟨⟨s,k⟩,rfl⟩ := ha
  rintro _ ⟨x,rfl⟩
  apply (finite_singleton (enc (path x (s.length+1)))).subset
  rintro _ ⟨⟨i,rfl⟩,n,h⟩
  have e : n = s.length+1 := by
    simpa only [path_length,List.length_cons] using congrArg List.length (enc.injective h)
  change enc (Nat.pair k i :: s) = enc (path x (s.length+1))
  exact h.symm.trans (congrArg (fun j => enc (path x j)) e)

noncomputable def tip : List ℕ → List ℕ
  | [] => []
  | i :: _ => enc.symm i

def coherent : List ℕ → Prop
  | [] => True
  | i :: s => coherent s ∧ ∃ m, i = enc (m :: tip s)

private theorem down {s t : List ℕ} (h : coherent t) (l : s <:+ t) :
    coherent s := by
  obtain ⟨u,rfl⟩ := l
  induction u with
  | nil => exact h
  | cons i u ih => exact ih h.1

theorem not_ramsey_of_small {A : Set (Set ℕ)} (ha : ADFamily A) (hs : seed ⊆ A)
    (hb : ∀ y, InIdeal A (ray y)) : ¬ PlusRamsey A := by
  have ht : PositiveBranching A {s | coherent s} := by
    refine ⟨trivial,fun _ _ h l => down h l,fun s h hi => ?_⟩
    apply infinite_range_of_injective (fan_injective (tip s))
    apply (ideal_traces_finite ha hi).subset
    rintro _ ⟨k,rfl⟩
    refine ⟨hs ⟨(tip s,k),rfl⟩,(fan_infinite (tip s) k).mono ?_⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨h,_,rfl⟩,⟨i,rfl⟩⟩
  intro hr
  obtain ⟨x,hx,hpos⟩ := hr.2 _ ht
  let y := fun n => (enc.symm (x n)).headD 0
  have eq (n : ℕ) : tip (path x n) = path y n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨_,m,hm⟩ := show coherent (x n :: path x n) from hx (n+1)
      change enc.symm (x n) = (enc.symm (x n)).headD 0 :: path y n
      rw [hm,Equiv.symm_apply_apply,ih]
      rfl
  apply hpos
  apply InIdeal.mono (hb y)
  rintro _ ⟨n,rfl⟩
  refine ⟨n+1,?_⟩
  change enc (path y (n+1)) = _
  rw [← eq]
  exact enc.apply_symm_apply _

theorem not_ramsey {A : Set (Set ℕ)} (ha : ADFamily A) (hs : seed ⊆ A)
    (hb : branches ⊆ A) : ¬ PlusRamsey A :=
  not_ramsey_of_small ha hs (fun y => inIdeal_of_mem (hb ⟨y,rfl⟩))

variable {A : Set (Set ℕ)}

private def compatible (a b : Set ℕ) := a ∈ Orthogonal branches ∧ b ∈ Orthogonal branches

private theorem compatible_off (ha : A.Infinite) (hp : A.Pairwise compatible)
    {a : Set ℕ} (h : a ∈ A) : a ∈ Orthogonal branches := by
  obtain ⟨b,hb,ne⟩ := ha.exists_notMem_finite (finite_singleton a)
  exact (hp hb h fun eq => ne eq).2

private theorem ad_branches (ha : R0.AlmostDisjoint A) (hp : A.Pairwise compatible) :
    R0.AlmostDisjoint (A ∪ branches) := by
  refine ⟨ha.1.mono subset_union_left,?_,?_⟩
  · intro a h
    exact Or.elim h (ha.2.1 _) (branches_ad.1 _)
  intro a h b k ne
  rcases h with h|h <;> rcases k with k|k
  · exact ha.2.2 _ h _ k ne
  · exact compatible_off ha.1 hp h _ k
  · rw [inter_comm]
    exact compatible_off ha.1 hp k _ h
  · exact branches_ad.2 _ h _ k ne

theorem ray_injective : Function.Injective ray := by
  intro x y e
  funext n
  have h : enc (path x (n+1)) ∈ ray y := by rw [← e]; exact mem_range_self _
  obtain ⟨m,hm⟩ := h
  have eq := enc.injective hm
  have len : m = n+1 := by simpa only [path_length] using congrArg List.length eq
  subst m
  exact (List.cons.inj eq).1.symm

theorem size_eq {A : Set (Set ℕ)} (hb : branches ⊆ A) : #A = 𝔠 := by
  have h : #(ℕ → ℕ) = 𝔠 := by simp only [mk_arrow,mk_nat,lift_id,aleph0_power_aleph0]
  have k : #branches = #(ℕ → ℕ) := by
    simpa only [lift_id] using! mk_range_eq_of_injective ray_injective
  refine le_antisymm ?_ ((k.trans h).ge.trans (mk_le_mk_of_subset hb))
  exact (mk_set_le _).trans_eq (by simp only [mk_set,mk_nat,two_power_aleph0])

theorem seed_branches : R0.AlmostDisjoint (seed ∪ branches) :=
  ad_branches seed_ad (fun _ h _ k _ => ⟨seed_orthogonal h,seed_orthogonal k⟩)

theorem zfc_example :
    ∃ A, MAD A ∧ #A = 𝔠 ∧ ¬ PlusRamsey A ∧ seed ⊆ A ∧ branches ⊆ A := by
  obtain ⟨A,h,ha⟩ := exists_mad_extension seed_branches
  have hs : seed ⊆ A := subset_union_left.trans h
  have hb : branches ⊆ A := subset_union_right.trans h
  exact ⟨A,ha,size_eq hb,not_ramsey ha.1.2 hs hb,hs,hb⟩

/-- Bookkeep at CH while keeping the continuum-sized set of branches
outside the small stage, yet orthogonal to every choice. Each stage can
also decline a new choice if its requirement is already permanent. -/
theorem run_ch {T : Type} [Nonempty T] (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (ht : #T ≤ 𝔠) (P : T → Set (Set ℕ) → Prop)
    (step : ∀ t B, R0.AlmostDisjoint B → B.Countable → ADFamily (B ∪ branches) →
      (∀ D, B ⊆ D → P t D) ∨
        ∃ s ∈ Orthogonal (B ∪ branches), s.Infinite ∧
          ∀ D, insert s B ⊆ D → P t D) :
    ∃ D, seed ⊆ D ∧ R0.AlmostDisjoint (D ∪ branches) ∧ ∀ t, P t D := by
  have size : #seed < 𝔠 :=
    (le_aleph0_iff_set_countable.mpr (countable_range _)).trans_lt aleph0_lt_continuum
  have aux (t : T) (B : Set (Set ℕ)) (hb : R0.AlmostDisjoint B)
      (hp : B.Pairwise compatible) (hc : #B < 𝔠) :
      ∃ b, (ADFamily (insert b B) ∧ (insert b B).Pairwise compatible) ∧
        ∀ D, insert b B ⊆ D → P t D := by
    rcases step t B hb (le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (hc.trans_eq ch)))
      (ad_branches hb hp).2 with done' | ⟨s,ho,hi,ok⟩
    · obtain ⟨b,hmem⟩ := hb.1.nonempty
      refine ⟨b,?_⟩
      rw [insert_eq_of_mem hmem]
      exact ⟨⟨hb.2,hp⟩,done'⟩
    have h (a) (hm : a ∈ insert s B) : a ∈ Orthogonal branches := by
      rcases mem_insert_iff.mp hm with rfl|ha
      · exact fun _ ha => ho _ (Or.inr ha)
      exact compatible_off hb.1 hp ha
    exact ⟨s,⟨ad_insert_orthogonal hb.2 hi (fun _ h => ho _ (Or.inl h)),
      fun a h₁ b h₂ _ => ⟨h a h₁,h b h₂⟩⟩,ok⟩
  obtain ⟨D,hD,hd,hp,hit⟩ := run_ad_pair ht P seed_ad size compatible
    (fun _ h₁ _ h₂ _ => ⟨seed_orthogonal h₁,seed_orthogonal h₂⟩) aux
  exact ⟨D,hD,ad_branches hd hp,hit⟩

end InfinitaryCombinatorics.MADTheory.BranchFans
