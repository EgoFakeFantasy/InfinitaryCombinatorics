import InfinitaryCombinatorics.Invariants.Ideal

/-! Maps between ideals. The witness for J ≤K K goes from the base of K
to the base of J. This direction gives opposite inequalities for cov and non. -/
namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal Invariants
universe u
variable {X Y Z : Type u} {J : SetIdeal X} {K : SetIdeal Y} {L : SetIdeal Z}

def Katetov (J : SetIdeal X) (K : SetIdeal Y) : Prop :=
  ∃ f : Y → X, ∀ s : Set X, J.Small (· ∈ s) → K.Small (· ∈ (f ⁻¹' s : Set Y))

def RudinKeisler (J : SetIdeal X) (K : SetIdeal Y) : Prop :=
  ∃ f : Y → X, K.pushforward f = J

theorem Katetov.refl (J : SetIdeal X) : Katetov J J := ⟨id,fun _ h => h⟩

theorem Katetov.trans (h : Katetov J K) (g : Katetov K L) : Katetov J L := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨k,hk⟩ := g
  exact ⟨f ∘ k, fun s hs => hk _ (hf s hs)⟩

theorem RudinKeisler.katetov (h : RudinKeisler J K) : Katetov J K := by
  obtain ⟨f,rfl⟩ := h
  exact ⟨f,fun _ hs => hs⟩

theorem RudinKeisler.trans (h : RudinKeisler J K) (g : RudinKeisler K L) :
    RudinKeisler J L := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨k,rfl⟩ := g
  exact ⟨f ∘ k, rfl⟩

theorem Katetov.non_le (h : Katetov J K) (hk : K.IsProper) : uniformity J ≤ uniformity K := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨s,hs,he⟩ := minimum_positive hk
  have hp : Positive J (f '' s) :=
    fun hn => hs (K.subset_small (hf _ hn) (fun _ hx => mem_image_of_mem _ hx))
  rw [← he]
  exact (minimumSize_le hp).trans mk_image_le

theorem Katetov.cov_le (h : Katetov J K) (hj : Admissible J) : covering K ≤ covering J := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨A,ha,he⟩ := minimum_cover hj
  let g : Set X → Set Y := fun s => f ⁻¹' s
  have hc : Cover K (g '' A) := by
    constructor
    · rintro _ ⟨s,hm,rfl⟩
      exact hf s (ha.1 s hm)
    · apply eq_univ_of_forall
      intro y
      have hy : f y ∈ ⋃₀ A := by rw [ha.2]; exact mem_univ _
      obtain ⟨s,hm,hys⟩ := hy
      exact ⟨g s, mem_image_of_mem _ hm, hys⟩
  rw [← he]
  exact (minimumSize_le hc).trans mk_image_le

theorem Katetov.rudinKeisler_of_ultra (h : Katetov J K)
    (hu : J.IsUltrafilterDual) (hk : K.IsProper) : RudinKeisler J K := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f, PcfProject.Ideal.ext fun s => ⟨fun hs => ?_, hf {x | s x}⟩⟩
  rcases hu.small_or_compl_small s with hj | hn
  · exact hj
  · have hs' : K.Small (fun i => s (f i)) := hs
    have ht := K.union_small hs' (hf {x | ¬ s x} hn)
    exact (hk (K.subset_small ht (fun y _ => em (s (f y))))).elim

end InfinitaryCombinatorics.SetIdeal
