import InfinitaryCombinatorics.MAD.VisitTrace

/-!
# Katětov and finite-to-one reductions between traces

A continuous map witnesses the reduction on branches. Its range
need only visit the prescribed set W infinitely often. The finite
alphabet condition is on the input, where compactness is needed
to make escape of the output lengths uniform.
-/
namespace InfinitaryCombinatorics.SetIdeal.VisitTrace
open Set

variable {X Y : Type}

theorem realize [Nonempty Y] (s : List Y) : ∃ y : ℕ → Y, PiNat.res y s.length = s := by
  induction s with
  | nil => exact ⟨Classical.ofNonempty,rfl⟩
  | cons i s ih =>
    obtain ⟨y,hy⟩ := ih
    let z (n : ℕ) := if n = s.length then i else y n
    have e : PiNat.res z s.length = PiNat.res y s.length :=
      PiNat.res_eq_res.mpr fun _ lt => if_neg lt.ne
    exact ⟨z,by rw [List.length_cons,PiNat.res_succ,e,hy]; simp [z]⟩

theorem finite_level [Finite Y] (k : ℕ) : {s : List Y | s.length = k}.Finite := by
  induction k with
  | zero =>
    exact (finite_singleton ([] : List Y)).subset fun _ h => List.length_eq_zero_iff.mp h
  | succ k ih =>
    refine (ih.biUnion fun s _ => (finite_univ (α := Y)).image (fun i => i :: s)).subset ?_
    intro s hs
    change s.length = k + 1 at hs
    cases s with
    | nil => exact False.elim (Nat.succ_ne_zero k hs.symm)
    | cons i s =>
      exact mem_iUnion₂.mpr ⟨s,Nat.succ.inj hs,i,mem_univ _,rfl⟩

variable {F : (ℕ → Y) → ℕ → X} {W : Set (List X)} {f : List Y → List X}
  {I : SetIdeal (ℕ → X)} {J : SetIdeal (ℕ → Y)}

theorem Schedule.finiteToOne [TopologicalSpace Y] [DiscreteTopology Y] [Finite Y] [Nonempty Y]
    (hf : Schedule F W f) (hc : Reads F) (hit : ∀ x, F x ∈ visits W) : FiniteToOne f := by
  classical
  refine (finiteToOne_iff f).mpr fun t => ?_
  choose m hm using fun x => hf.reads hc hit x (t.length + 1)
  let U (x : ℕ → Y) := PiNat.cylinder x (m x)
  have op (x) : IsOpen (U x) := PiNat.isOpen_cylinder _ x _
  have all : (univ : Set (ℕ → Y)) ⊆ ⋃ x, U x :=
    fun x _ => mem_iUnion.mpr ⟨x,PiNat.self_mem_cylinder _ _⟩
  obtain ⟨d,cover⟩ := isCompact_univ.elim_finite_subcover _ op all
  obtain ⟨M,hM⟩ := (d.finite_toSet.image m).bddAbove
  refine ((finite_lt_nat M).biUnion fun k _ => finite_level k).subset ?_
  intro s hs
  refine mem_iUnion₂.mpr ⟨s.length,?_,rfl⟩
  change s.length < M
  by_contra! le
  obtain ⟨y,hy⟩ := realize s
  obtain ⟨x,hx,mem⟩ := mem_iUnion₂.mp (cover (mem_univ y))
  unfold U at mem
  rw [PiNat.cylinder_eq_res] at mem
  have l := (hm x y mem s.length ((hM (mem_image_of_mem m hx)).trans le)).1
  change f s = t at hs
  rw [hy,hs] at l
  exact Nat.not_succ_le_self _ l

/-- A prefix-reading map suffices, without choosing a topology. -/
theorem reduce [Nonempty Y] (hc : Reads F) (hit : ∀ x, F x ∈ visits W)
    (map : ∀ a : Set (ℕ → X), I.Small (· ∈ a) → J.Small (· ∈ (F ⁻¹' a : Set (ℕ → Y)))) :
    Katetov ((ideal I).localize (· ∈ W)) (ideal J) := by
  obtain ⟨_,_,hw⟩ := hit Classical.ofNonempty 0
  obtain ⟨f,hf⟩ := schedule F (Set.nonempty_of_mem hw)
  exact ⟨f,fun a ha => J.subset_small (map (visits (a ∩ W)) ha)
    (fun _ hx => hf.transfer hc hit a hx)⟩

theorem reduce_finite [TopologicalSpace Y] [DiscreteTopology Y] [Finite Y] [Nonempty Y]
    (hc : Reads F) (hit : ∀ x, F x ∈ visits W)
    (map : ∀ a : Set (ℕ → X), I.Small (· ∈ a) → J.Small (· ∈ (F ⁻¹' a : Set (ℕ → Y)))) :
    KatetovBlass ((ideal I).localize (· ∈ W)) (ideal J) := by
  obtain ⟨_,_,hw⟩ := hit Classical.ofNonempty 0
  obtain ⟨f,hf⟩ := schedule F (Set.nonempty_of_mem hw)
  exact ⟨f,hf.finiteToOne hc hit,fun a ha => J.subset_small (map (visits (a ∩ W)) ha)
    (fun _ hx => hf.transfer hc hit a hx)⟩

/-- Meza-Alcántara's continuous Katětov reduction theorem. -/
theorem continuous_katetov [TopologicalSpace X] [DiscreteTopology X]
    [TopologicalSpace Y] [DiscreteTopology Y] [Nonempty Y] (hc : Continuous F)
    (map : ∀ a : Set (ℕ → X), I.Small (· ∈ a) → J.Small (· ∈ (F ⁻¹' a : Set (ℕ → Y)))) :
    Katetov (ideal I) (ideal J) := by
  obtain ⟨f,hf⟩ := schedule F (univ_nonempty : (univ : Set (List X)).Nonempty)
  have hit (x) : F x ∈ visits univ := fun n => ⟨n,le_rfl,mem_univ _⟩
  refine ⟨f,fun a ha => J.subset_small (map (visits a) ha) ?_⟩
  intro x hx
  have h := hf.transfer (reads_of_continuous hc) hit a hx
  rwa [inter_univ] at h

theorem full_visits [Nonempty X] (I : SetIdeal (ℕ → X)) (hit : ∀ x, x ∈ visits W) :
    Katetov ((ideal I).localize (· ∈ W)) (ideal I) :=
  reduce (F := id) (fun _ k => ⟨k,fun _ h => h⟩) hit (fun _ h => h)

theorem full_visits_finite [TopologicalSpace X] [DiscreteTopology X] [Finite X] [Nonempty X]
    (I : SetIdeal (ℕ → X)) (hit : ∀ x, x ∈ visits W) :
    KatetovBlass ((ideal I).localize (· ∈ W)) (ideal I) :=
  reduce_finite (F := id) (fun _ k => ⟨k,fun _ h => h⟩) hit (fun _ h => h)

end InfinitaryCombinatorics.SetIdeal.VisitTrace
