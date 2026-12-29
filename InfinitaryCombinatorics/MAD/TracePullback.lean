import InfinitaryCombinatorics.MAD.TraceRestriction
import InfinitaryCombinatorics.MAD.TraceObstruction
import InfinitaryCombinatorics.MAD.ChainWidthMaximum
import InfinitaryCombinatorics.MAD.ActiveGenerators

/-!
# Pulling back trace obstructions

Restriction along a finite-to-one map preserves pairwise orthogonality.
Transporting the obstruction itself works along every map. The target
ideal records only the part of each fiber inside the chosen domain T.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal

variable {ι : Type}

theorem OrthogonalIdeals.restrictAlong {K : ι → SetIdeal ℕ} {p : ℕ → ℕ}
    (orth : OrthogonalIdeals K) (hp : FiniteToOne p) :
    OrthogonalIdeals (fun i => (K i).restrictAlong p) := by
  intro i j ne a ha b hb
  have fin := orth i j ne (p '' a) ((small_restrictAlong_iff (K i) p a).mp ha)
    (p '' b) ((small_restrictAlong_iff (K j) p b).mp hb)
  exact (hp _ fin).subset fun _ m => ⟨mem_image_of_mem p m.1,mem_image_of_mem p m.2⟩

/-- A finite cover by restricted components gives a finite cover by their
images. Conversely every small set in a component pulls back to a small
set in its restriction. -/
private theorem components_pushforward (K : ι → SetIdeal ℕ) (J : SetIdeal ℕ)
    (p : ℕ → ℕ) (T : Set ℕ) :
    ((generatedMod J (componentSets (fun i => (K i).restrictAlong p))).localize
      (· ∈ T)).pushforward p =
      generatedMod ((J.localize (· ∈ T)).pushforward p) (componentSets K) := by
  let A := componentSets (fun i => (K i).restrictAlong p)
  let L := generatedMod J A
  have back : PcfProject.Ideal.Le
      (generatedMod ((J.localize (· ∈ T)).pushforward p) (componentSets K))
      ((L.localize (· ∈ T)).pushforward p) := by
    refine generatedMod_le_iff.mpr
      ⟨fun q hq => le_generatedMod J A (fun i => q (p i) ∧ i ∈ T) hq,?_⟩
    rintro s ⟨i,hs⟩
    have mem : p ⁻¹' s ∈ A :=
      ⟨i,(small_restrictAlong_iff (K i) p _).mpr
        ((K i).subset_small hs fun _ m => image_preimage_subset p s m)⟩
    exact L.subset_small (generatedMod_mem J mem) fun _ m => m.1
  apply PcfProject.Ideal.ext
  intro q
  refine ⟨fun small => ?_,back q⟩
  let s := {n | q n}
  obtain ⟨F,fin,sub,rest⟩ := (generatedMod_small J A ((p ⁻¹' s) ∩ T)).mp small
  refine (generatedMod_small ((J.localize (· ∈ T)).pushforward p) (componentSets K) s).mpr
    ⟨Set.image p '' F,fin.image _,?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨i,hi⟩ := sub ha
    exact ⟨i,(small_restrictAlong_iff (K i) p a).mp hi⟩
  · change J.Small (fun n => p n ∈ (s \ ⋃₀ (Set.image p '' F)) ∧ n ∈ T)
    apply J.subset_small rest
    intro n hn
    refine ⟨⟨hn.1.1,hn.2⟩,?_⟩
    rintro ⟨a,ha,m⟩
    exact hn.1.2 ⟨p '' a,mem_image_of_mem (Set.image p) ha,mem_image_of_mem p m⟩

theorem traceObstruction_restrictAlong_iff (K : ι → SetIdeal ℕ) (J : SetIdeal ℕ)
    (p : ℕ → ℕ) (T : Set ℕ) (θ : Cardinal.{0}) :
    TraceObstruction (fun i => (K i).restrictAlong p) J T θ ↔
      TraceObstruction K ((J.localize (· ∈ T)).pushforward p) (p '' T) θ := by
  let L := generatedMod J (componentSets (fun i => (K i).restrictAlong p))
  have pos : Positive L T ↔
      Positive (generatedMod ((J.localize (· ∈ T)).pushforward p) (componentSets K)) (p '' T) := by
    rw [← components_pushforward]
    change (¬ L.Small (· ∈ T)) ↔ (¬ L.Small (fun n => p n ∈ p '' T ∧ n ∈ T))
    exact not_congr ⟨fun h => L.subset_small h fun _ m => m.2,
      fun h => L.subset_small h fun _ m => ⟨mem_image_of_mem p m,m⟩⟩
  have active : activeTraces (fun i => (K i).restrictAlong p) J T =
      activeTraces K ((J.localize (· ∈ T)).pushforward p) (p '' T) :=
    Set.ext fun i => traceActive_restrictAlong_iff (K i) J p T
  unfold TraceObstruction
  rw [active]
  exact and_congr pos (and_congr Iff.rfl (forall_congr' fun i =>
    forall_congr' fun _ => hasTraceMaximum_restrictAlong_iff (K i) J p T))

end InfinitaryCombinatorics.MADTheory
