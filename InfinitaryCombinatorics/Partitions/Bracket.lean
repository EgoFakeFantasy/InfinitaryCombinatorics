import InfinitaryCombinatorics.Partitions.Calculus

/-! Square-bracket partition relations on distinct pairs. The cardinal
argument is the exact size of the subdomain. A negative witness is
the existing predicate `AllColors` on a single symmetric colouring. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u v w
variable {V W : Type u} {K : Type v} {L : Type w} {μ ν : Cardinal.{u}}

namespace PairColoring

def colorsOn (c : PairColoring V K) (s : Set V) : Set K :=
  {k | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ c.color x y = k}

def Omits (c : PairColoring V K) (s : Set V) (k : K) : Prop := k ∉ c.colorsOn s

theorem omits_iff {c : PairColoring V K} {s : Set V} {k : K} :
    c.Omits s k ↔ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c.color x y ≠ k := by
  simp [Omits,colorsOn]

theorem colorsOn_mono (c : PairColoring V K) {s t : Set V} (l : s ⊆ t) :
    c.colorsOn s ⊆ c.colorsOn t := by
  rintro _ ⟨x,hx,y,hy,ne,rfl⟩
  exact ⟨x,l hx,y,l hy,ne,rfl⟩

theorem Omits.mono {c : PairColoring V K} {s t : Set V} {k : K}
    (h : c.Omits t k) (l : s ⊆ t) : c.Omits s k :=
  fun m => h (c.colorsOn_mono l m)

theorem colorsOn_pullback (c : PairColoring V K) (e : W ↪ V) (s : Set W) :
    (c.pullback e).colorsOn s = c.colorsOn (e '' s) := by
  ext k
  constructor
  · rintro ⟨x,hx,y,hy,ne,m⟩
    exact ⟨e x,mem_image_of_mem _ hx,e y,mem_image_of_mem _ hy,e.injective.ne ne,m⟩
  rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,ne,m⟩
  exact ⟨x,hx,y,hy,fun h => ne (congrArg e h),m⟩

theorem colorsOn_recolor (c : PairColoring V K) (f : K → L) (s : Set V) :
    (c.recolor f).colorsOn s = f '' c.colorsOn s := by
  ext k
  constructor
  · rintro ⟨x,hx,y,hy,ne,m⟩
    exact ⟨_,⟨x,hx,y,hy,ne,rfl⟩,m⟩
  rintro ⟨_,⟨x,hx,y,hy,ne,rfl⟩,rfl⟩
  exact ⟨x,hx,y,hy,ne,rfl⟩

theorem mem_colorsOn_iff_lt [LinearOrder V] {c : PairColoring V K} {s : Set V} {k : K} :
    k ∈ c.colorsOn s ↔ ∃ x ∈ s, ∃ y ∈ s, x < y ∧ c.color x y = k := by
  constructor
  · rintro ⟨x,hx,y,hy,ne,m⟩
    rcases ne.lt_or_gt with l | l
    · exact ⟨x,hx,y,hy,l,m⟩
    exact ⟨y,hy,x,hx,l,(c.symm _ _).trans m⟩
  rintro ⟨x,hx,y,hy,l,m⟩
  exact ⟨x,hx,y,hy,l.ne,m⟩

end PairColoring

def PairBracket (V : Type u) (K : Type v) (μ : Cardinal.{u}) : Prop :=
  ∀ c : PairColoring V K, ∃ s : Set V, #s = μ ∧ ∃ k, c.Omits s k

/-- κ → [μ]²_θ, in the same argument order as `Arrow`. -/
def BracketArrow (κ μ θ : Cardinal.{u}) : Prop := PairBracket κ.out θ.out μ

theorem not_pairBracket_iff :
    ¬ PairBracket V K μ ↔ ∃ c : PairColoring V K, AllColors c μ := by
  classical
  simp only [PairBracket,not_forall,not_exists,not_and,PairColoring.Omits,not_not]
  rfl

theorem allColors_iff_large {c : PairColoring V K} :
    AllColors c μ ↔ ∀ s : Set V, μ ≤ #s → c.colorsOn s = Set.univ := by
  constructor
  · intro h s hs
    obtain ⟨t,l,e⟩ := le_mk_iff_exists_subset.mp hs
    exact eq_univ_of_forall (fun k => c.colorsOn_mono l (h t e k))
  intro h s e k
  change k ∈ c.colorsOn s
  rw [h s e.ge]
  exact mem_univ _

theorem AllColors.pullback {c : PairColoring V K} (h : AllColors c μ) (e : W ↪ V) :
    AllColors (c.pullback e) μ := by
  intro s hs k
  change k ∈ (c.pullback e).colorsOn s
  rw [c.colorsOn_pullback]
  exact h _ ((mk_image_eq e.injective).trans hs) k

theorem AllColors.larger {c : PairColoring V K} (h : AllColors c μ) (l : μ ≤ ν) :
    AllColors c ν := allColors_iff_large.mpr fun s hs => allColors_iff_large.mp h s (l.trans hs)

theorem PairBracket.thin (h : PairBracket V K μ) (l : ν ≤ μ) : PairBracket V K ν := by
  intro c
  obtain ⟨s,hs,k,hk⟩ := h c
  obtain ⟨t,sub,eq⟩ := le_mk_iff_exists_subset.mp (l.trans_eq hs.symm)
  exact ⟨t,eq,k,hk.mono sub⟩

theorem PairBracket.embed (h : PairBracket V K μ) (e : V ↪ W) : PairBracket W K μ := by
  intro c
  obtain ⟨s,hs,k,hk⟩ := h (c.pullback e)
  exact ⟨_,(mk_image_eq e.injective).trans hs,k,by
    unfold PairColoring.Omits at *
    rwa [← c.colorsOn_pullback]⟩

theorem PairBracket.more_colors (h : PairBracket V K μ) {f : L → K}
    (onto : Function.Surjective f) : PairBracket V L μ := by
  intro c
  obtain ⟨s,hs,k,hk⟩ := h (c.recolor f)
  obtain ⟨l,rfl⟩ := onto k
  refine ⟨s,hs,l,fun m => hk ?_⟩
  rw [c.colorsOn_recolor]
  exact mem_image_of_mem _ m

theorem bracketArrow_iff {κ θ : Cardinal.{u}} {C : Type u} (hv : #V = κ) (hc : #C = θ) :
    BracketArrow κ μ θ ↔ PairBracket V C μ := by
  obtain ⟨e⟩ := Cardinal.eq.mp (hv.trans (mk_out κ).symm)
  obtain ⟨d⟩ := Cardinal.eq.mp (hc.trans (mk_out θ).symm)
  exact ⟨fun h => (PairBracket.embed h e.symm.toEmbedding).more_colors d.surjective,
    fun h => (h.embed e.toEmbedding).more_colors d.symm.surjective⟩

theorem PairPartition.bracket [Nontrivial K] (h : PairPartition V K μ) :
    PairBracket V K μ := by
  by_contra no
  obtain ⟨_,hc⟩ := not_pairBracket_iff.mp no
  exact hc.not_partition h

end InfinitaryCombinatorics
