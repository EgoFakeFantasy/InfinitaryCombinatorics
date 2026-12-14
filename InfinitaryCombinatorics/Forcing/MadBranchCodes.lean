import InfinitaryCombinatorics.MAD.Analytic
import InfinitaryCombinatorics.MAD.SacksNewReal
import InfinitaryCombinatorics.MAD.SacksTraceKB
import InfinitaryCombinatorics.MAD.Katetov
import InfinitaryCombinatorics.MAD.BranchFans

/-!
# A Cantor subfamily gives a Sacks-trace reduction

Brendle–Yatabe, *Forcing indestructibility of MAD families*,
introduction (p. 2), and Theorem 2.4.5. Instead of choosing only the
literal binary-tree example, label cylinders for a family whose
single-coordinate membership tests are open. A small set meets just
finitely many old members infinitely. Thus it has finitely many visiting
branches under our labels, stronger than the required countable bound.
After passing to a different, injective Katětov map we only retain the
countable bound.
-/
namespace InfinitaryCombinatorics.Forcing.BranchCodes
open Set Cardinal SetIdeal MADTheory MADTheory.BranchFans

variable {A : Set (Set ℕ)} {f : Sacks.Space → Set ℕ}

/-- A single ground labelling for all small sets at once. -/
theorem finite_labels (ha : ADFamily A) (sub : range f ⊆ A)
    (inj : Function.Injective f) (op : ∀ i : ℕ, IsOpen {x | i ∈ f x}) :
    ∃ k : List Bool → ℕ, ∀ s : Set ℕ, InIdeal A s → (Sacks.visits (k ⁻¹' s)).Finite := by
  have many (x : Sacks.Space) (n : ℕ) : ∃ i ≥ n, i ∈ f x := by
    obtain ⟨i,hi,gt⟩ := (ha.1 _ (sub (mem_range_self x))).exists_gt n
    exact ⟨i,gt.le,hi⟩
  obtain ⟨k,hk⟩ := Sacks.cylinder_labels op many
  refine ⟨k,?_⟩
  intro s hs
  apply ((ideal_traces_finite ha hs).preimage inj.injOn).subset
  intro x hx
  refine ⟨sub (mem_range_self x),infinite_of_forall_exists_gt ?_⟩
  intro n
  obtain ⟨N,hN⟩ := hk x (n+1)
  obtain ⟨m,l,hm⟩ := hx N
  exact ⟨_,⟨hm,(hN m l).2⟩,(hN m l).1⟩

theorem reduction (ha : ADFamily A) (sub : range f ⊆ A)
    (inj : Function.Injective f) (op : ∀ i : ℕ, IsOpen {x | i ∈ f x}) :
    Katetov (generatedIdeal A) Sacks.trace := by
  obtain ⟨k,hk⟩ := finite_labels ha sub inj op
  exact ⟨k,fun s h => Sacks.trace_small.mpr (hk s h).countable⟩

theorem cantor (ha : ADFamily A) {g : Sacks.Space → Sacks.Space}
    (sub : range g ⊆ adCodes A) (cont : Continuous g) (inj : Function.Injective g) :
    Katetov (generatedIdeal A) Sacks.trace := by
  let f (x : Sacks.Space) := {i | g x i = true}
  apply reduction (f := f) ha
  · rintro _ ⟨x,rfl⟩
    exact sub (mem_range_self x)
  · intro x y e
    apply inj
    funext i
    have eq : g x i = true ↔ g y i = true := Set.ext_iff.mp e i
    cases hx : g x i <;> cases hy : g y i <;> simp [hx,hy] at eq ⊢
  intro i
  exact (isOpen_discrete ({true} : Set Bool)).preimage ((continuous_apply i).comp cont)

/-- Any uncountable Borel *subfamily* suffices. The ambient MAD
need not itself have any descriptive regularity. -/
theorem borel (ha : ADFamily A) {Y : Set Sacks.Space} (sub : Y ⊆ adCodes A)
    (hY : MeasurableSet Y) (big : ¬ Y.Countable) :
    Katetov (generatedIdeal A) Sacks.trace := by
  obtain ⟨g,hg,cont,inj⟩ := Sacks.perfect_injection hY big
  exact cantor ha (hg.trans sub) cont inj

private theorem lift_path {x y : Sacks.Space} {n : ℕ} (h : y ∈ PiNat.cylinder x n) :
    MadMiller.path (fun i => (y i).toNat) n =
      MadMiller.path (fun i => (x i).toNat) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [MadMiller.path,MadMiller.path,h n (Nat.lt_succ_self n)]
    exact congrArg (List.cons _) (ih (PiNat.cylinder_anti x (Nat.le_succ n) h))

/-- Literal branch members: use only the binary rays in the full fan tree. -/
theorem branches_reduction (ha : ADFamily A) (sub : branches ⊆ A) :
    Katetov (generatedIdeal A) Sacks.trace := by
  let f (x : Sacks.Space) := ray (fun i => (x i).toNat)
  apply reduction (f := f) ha
  · rintro _ ⟨x,rfl⟩
    exact sub (mem_range_self _)
  · intro x y e
    funext i
    have he : (x i).toNat = (y i).toNat := congrFun (ray_injective e) i
    cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at he ⊢
  intro i
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨n,rfl⟩
  exact Filter.mem_of_superset
    ((PiNat.isOpen_cylinder _ x n).mem_nhds (PiNat.self_mem_cylinder _ _))
    (fun y h => ⟨n,congrArg enc (lift_path h)⟩)

theorem branches_kb (ha : R0.AlmostDisjoint A) (sub : branches ⊆ A) :
    KatetovBlass (generatedIdeal A) Sacks.trace :=
  (Sacks.trace_iff_katetovBlass (generated_admissible ha)).mp (branches_reduction ha.2 sub)

end InfinitaryCombinatorics.Forcing.BranchCodes
