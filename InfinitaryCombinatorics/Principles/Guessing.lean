import InfinitaryCombinatorics.Principles.Diamond
import InfinitaryCombinatorics.PCF.Reflection

/-! Club guessing lists, their restrictions, and simultaneous reflection. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u
variable {X : Type u} [LinearOrder X] {S T : Set X}

def DiamondStarOn (S : Set X) : Prop :=
  Stationary S ∧ ∃ d : X → X → Set X, (∀ x i, d x i ⊆ Iio x) ∧
    ∀ A : Set X, ∃ C, IsClub C ∧ ∀ x ∈ S ∩ C, ∃ i < x, d x i = A ∩ Iio x

def DiamondPlusOn (S : Set X) : Prop :=
  Stationary S ∧ ∃ d : X → X → Set X, (∀ x i, d x i ⊆ Iio x) ∧
    ∀ A : Set X, ∃ C, IsClub C ∧ ∀ x ∈ S ∩ C,
      (∃ i < x, d x i = A ∩ Iio x) ∧ ∃ j < x, d x j = C ∩ Iio x

theorem DiamondPlusOn.star (h : DiamondPlusOn S) : DiamondStarOn S := by
  obtain ⟨hs,d,hd,hg⟩ := h
  refine ⟨hs,d,hd,fun a => ?_⟩
  obtain ⟨c,hc,he⟩ := hg a
  exact ⟨c,hc,fun x hx => (he x hx).1⟩

theorem DiamondStarOn.restrict (h : DiamondStarOn S) (ht : Stationary T) (e : T ⊆ S) :
    DiamondStarOn T := by
  obtain ⟨_,d,hd,hg⟩ := h
  refine ⟨ht,d,hd,fun a => ?_⟩
  obtain ⟨c,hc,he⟩ := hg a
  exact ⟨c,hc,fun x hx => he x ⟨e hx.1,hx.2⟩⟩

variable [WellFoundedLT X]

theorem DiamondStarOn.minus (h : DiamondStarOn S) (hc : Order.cof X ≠ ℵ₀) :
    DiamondMinusOn S := by
  obtain ⟨hs,d,hd,hg⟩ := h
  refine ⟨d,hd,fun a => ?_⟩
  obtain ⟨c,hc',he⟩ := hg a
  exact (hs.inter_club hc' hc).mono fun x hx => ⟨hx.1,he x hx⟩

theorem DiamondStarOn.diamond [Infinite X] [NoMaxOrder X] (h : DiamondStarOn S)
    (hc : Order.cof X ≠ ℵ₀) (hi : ∀ x : X, #(Iic x) < Order.cof X)
    (ht : Stationary T) (e : T ⊆ S) : DiamondOn T :=
  (((h.restrict ht e).minus hc).diamond hc hi)

theorem DiamondStarOn.simultaneous (h : DiamondStarOn S)
    (hc : Order.cof X ≠ ℵ₀) (hi : ∀ x : X, #(Iic x) < Order.cof X) :
    ∃ d : X → X → Set X, (∀ x i, d x i ⊆ Iio x) ∧
      ∀ A : X → Set X, ∃ C, IsClub C ∧ ∀ x ∈ S ∩ C, ∀ y < x, ∃ i < x, d x i = A y ∩ Iio x := by
  obtain ⟨_,d,hd,hg⟩ := h
  refine ⟨d,hd,fun A => ?_⟩
  choose C hC he using fun i => hg (A i)
  have diag := PcfProject.diagonalClubHypothesis_of_small_initial_segments hc
    (alpha := X) (fun x => by simpa using hi x)
  exact ⟨_,diag C hC,fun x hx y hy => he y x ⟨hx.1,hx.2 y hy⟩⟩

def ReflectionPoints (A : Set (Set X)) : Set X :=
  {z | z ∈ PcfProject.StrictLimitPoints (Set.univ : Set X) ∧ ℵ₀ < Order.cof (Iio z) ∧
    ∀ s ∈ A, Stationary {x : Iio z | x.val ∈ s}}

def SimultaneousReflection (S : Set X) (μ : Cardinal.{u}) :=
  ∀ A : Set (Set X), A.Nonempty → #A ≤ μ → (∀ s ∈ A, s ⊆ S ∧ Stationary s) →
    (ReflectionPoints A).Nonempty

def FiniteReflection (S : Set X) :=
  ∀ n : ℕ, SimultaneousReflection S n

omit [WellFoundedLT X] in
theorem SimultaneousReflection.mono {μ ν : Cardinal.{u}}
    (h : SimultaneousReflection S μ) (e : T ⊆ S) (l : ν ≤ μ) : SimultaneousReflection T ν :=
  fun A ha hc hs => h A ha (hc.trans l) fun s hm => ⟨(hs s hm).1.trans e,(hs s hm).2⟩

omit [WellFoundedLT X] in
theorem reflects_iff_single :
    Reflects X ↔ SimultaneousReflection (Set.univ : Set X) 1 := by
  constructor
  · intro h A ha hc hs
    obtain ⟨s,hm⟩ := ha
    have hn := h s (hs s hm).2
    unfold Nonreflecting at hn
    push Not at hn
    obtain ⟨z,hz,hco,hst⟩ := hn
    refine ⟨z,hz,hco,fun t ht => ?_⟩
    have e : t = s := (Cardinal.mk_le_one_iff_set_subsingleton.mp hc) ht hm
    exact e.symm ▸ hst
  · intro h s hs hn
    obtain ⟨z,hz,hco,hst⟩ := h {s} (singleton_nonempty _) (by simp)
      (by rintro _ (rfl : _ = s); exact ⟨subset_univ _,hs⟩)
    exact hn z hz hco (hst _ (mem_singleton _))

theorem SimultaneousReflection.stationary {μ : Cardinal.{u}} (h : SimultaneousReflection S μ)
    (hc : Order.cof X ≠ ℵ₀) (A : Set (Set X)) (ha : A.Nonempty) (hk : #A ≤ μ)
    (hs : ∀ s ∈ A, s ⊆ S ∧ Stationary s) : Stationary (ReflectionPoints A) := by
  intro C hC
  let f (s : Set X) := s ∩ C
  have hf : ∀ t ∈ f '' A, t ⊆ S ∧ Stationary t := by
    rintro _ ⟨s,hm,rfl⟩
    exact ⟨inter_subset_left.trans (hs s hm).1, (hs s hm).2.inter_club hC hc⟩
  obtain ⟨z,hz,hco,hst⟩ := h _ (ha.image f) (mk_image_le.trans hk) hf
  refine ⟨z,⟨hz,hco,fun s hm => (hst _ (mem_image_of_mem _ hm)).mono fun _ e => e.1⟩,?_⟩
  obtain ⟨s,hm⟩ := ha
  have hu := PcfProject.stationary_isCofinal (hst _ (mem_image_of_mem _ hm))
  apply PcfProject.strictLimitPoints_subset_of_dirSupClosed hC.dirSupClosed
  refine ⟨hz.1,fun x hx => ?_⟩
  obtain ⟨y,_,hy,hy'⟩ := hz.2 x hx
  obtain ⟨w,hw,hle⟩ := hu ⟨y,hy'⟩
  exact ⟨w.val,hw.2,hy.trans_le hle,w.property⟩

end InfinitaryCombinatorics
