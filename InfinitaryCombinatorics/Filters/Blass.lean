import InfinitaryCombinatorics.Filters.Reductions
import InfinitaryCombinatorics.Invariants.IdealSystems

/-! Finite-to-one reductions and the reverse-inclusion order on filters. -/
namespace InfinitaryCombinatorics.SetIdeal
open Set Invariants Invariants.Relational
universe u
variable {X Y Z : Type u} {J : SetIdeal X} {K : SetIdeal Y} {L : SetIdeal Z}

def FiniteToOne (f : Y → X) := ∀ s : Set X, s.Finite → (f ⁻¹' s).Finite

theorem finiteToOne_iff (f : Y → X) :
    FiniteToOne f ↔ ∀ x, (f ⁻¹' {x}).Finite := by
  refine ⟨fun h x => h _ (finite_singleton _),fun h s hs => ?_⟩
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert x s _ _ ih =>
    rw [← singleton_union,preimage_union]
    exact (h x).union ih

theorem FiniteToOne.comp {f : Y → X} {g : Z → Y} (hf : FiniteToOne f)
    (hg : FiniteToOne g) : FiniteToOne (f ∘ g) := fun _ hs => hg _ (hf _ hs)

def KatetovBlass (J : SetIdeal X) (K : SetIdeal Y) :=
  ∃ f : Y → X, FiniteToOne f ∧ ∀ s : Set X, J.Small (· ∈ s) → K.Small (· ∈ (f ⁻¹' s : Set Y))

def RudinBlass (J : SetIdeal X) (K : SetIdeal Y) :=
  ∃ f : Y → X, FiniteToOne f ∧ K.pushforward f = J

theorem KatetovBlass.refl (J : SetIdeal X) : KatetovBlass J J :=
  ⟨id,fun _ h => h,fun _ h => h⟩

theorem RudinBlass.refl (J : SetIdeal X) : RudinBlass J J :=
  ⟨id,fun _ h => h,rfl⟩

theorem KatetovBlass.trans (h : KatetovBlass J K) (k : KatetovBlass K L) :
    KatetovBlass J L := by
  obtain ⟨f,hf,p⟩ := h
  obtain ⟨g,hg,q⟩ := k
  exact ⟨f ∘ g,hf.comp hg,fun _ hs => q _ (p _ hs)⟩

theorem RudinBlass.trans (h : RudinBlass J K) (k : RudinBlass K L) : RudinBlass J L := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨g,hg,rfl⟩ := k
  exact ⟨f ∘ g,hf.comp hg,rfl⟩

theorem RudinBlass.rk (h : RudinBlass J K) : RudinKeisler J K := by
  obtain ⟨f,_,e⟩ := h
  exact ⟨f,e⟩

theorem RudinBlass.kb (h : RudinBlass J K) : KatetovBlass J K := by
  obtain ⟨f,hf,rfl⟩ := h
  exact ⟨f,hf,fun _ hs => hs⟩

theorem KatetovBlass.katetov (h : KatetovBlass J K) : Katetov J K := by
  obtain ⟨f,_,p⟩ := h
  exact ⟨f,p⟩

theorem kb_iff_rb (hu : J.IsUltrafilterDual) (hk : K.IsProper) :
    KatetovBlass J K ↔ RudinBlass J K := by
  refine ⟨?_,RudinBlass.kb⟩
  rintro ⟨f,hf,p⟩
  refine ⟨f,hf,PcfProject.Ideal.ext fun s => ⟨fun hs => ?_,p {x | s x}⟩⟩
  rcases hu.small_or_compl_small s with hj | hn
  · exact hj
  · have h : K.Small (fun i => s (f i)) := hs
    have ht := K.union_small h (p {x | ¬ s x} hn)
    exact (hk (K.subset_small ht (fun y _ => em (s (f y))))).elim

theorem Katetov.membership_gt (h : Katetov J K) : GT (membership K) (membership J) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun s => ⟨_,hf _ s.property⟩,fun _ _ h => h⟩

def FilterTukey (F : Filter X) (G : Filter Y) :=
  Tukey (OrderDual {s : Set X // s ∈ F}) (OrderDual {s : Set Y // s ∈ G})

theorem RudinKeisler.filterTukey (h : RudinKeisler J K) :
    FilterTukey (dual J) (dual K) := by
  obtain ⟨f,rfl⟩ := h
  have him (s : Set Y) (hs : s ∈ dual K) : f '' s ∈ dual (K.pushforward f) :=
    show f ⁻¹' (f '' s) ∈ dual K from Filter.mem_of_superset hs (subset_preimage_image f s)
  refine ⟨fun s => ⟨f ⁻¹' s.val,s.property⟩,fun t => ⟨f '' t.val,him _ t.property⟩,?_⟩
  intro s t h
  exact image_subset_iff.mpr h

theorem RudinBlass.filterTukey (h : RudinBlass J K) :
    FilterTukey (dual J) (dual K) := h.rk.filterTukey

end InfinitaryCombinatorics.SetIdeal
