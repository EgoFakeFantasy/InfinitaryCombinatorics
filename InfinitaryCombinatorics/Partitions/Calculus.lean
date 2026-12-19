import InfinitaryCombinatorics.Partitions.PairPartition
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Partition calculus on fixed bases. Exact cardinalities are preserved by
embeddings and by thinning. Diagonal values never enter the pair relation. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u v
variable {V W : Type u} {K L : Type v} {μ ν : Cardinal.{u}}

theorem PairPartition.thin (h : PairPartition V K μ) (hle : ν ≤ μ) :
    PairPartition V K ν := by
  intro c
  obtain ⟨s, k, hs, hc⟩ := h c
  obtain ⟨t, ht, he⟩ := le_mk_iff_exists_subset.mp (hle.trans hs.ge)
  exact ⟨t, k, he, hc.mono ht⟩

theorem PairPartition.embed (h : PairPartition V K μ) (e : V ↪ W) :
    PairPartition W K μ := by
  intro c
  obtain ⟨s, k, hs, hc⟩ := h (c.pullback e)
  exact ⟨e '' s, k, (mk_image_eq e.injective).trans hs,
    (c.monochromatic_pullback e s k).mp hc⟩

theorem PairPartition.fewer_colors (h : PairPartition V K μ) (e : L ↪ K) [Nonempty L] :
    PairPartition V L μ := by
  intro c
  obtain ⟨s, k, hs, hc⟩ := h (c.recolor e)
  refine ⟨s, Function.invFun e k, hs, fun x hx y hy hxy => ?_⟩
  rw [← hc x hx y hy hxy]
  exact (Function.leftInverse_invFun e.injective _).symm

/-- κ → (μ)²_θ with all carriers chosen in the universe of κ. -/
def Arrow (κ μ θ : Cardinal.{u}) : Prop := PairPartition κ.out θ.out μ

theorem arrow_iff {κ θ : Cardinal.{u}} {X C : Type u} (hx : #X = κ) (hc : #C = θ)
    [Nonempty C] : Arrow κ μ θ ↔ PairPartition X C μ := by
  obtain ⟨e⟩ := Cardinal.eq.mp (hx.trans (mk_out κ).symm)
  obtain ⟨d⟩ := Cardinal.eq.mp (hc.trans (mk_out θ).symm)
  letI : Nonempty θ.out := Nonempty.map d inferInstance
  exact ⟨fun h => (PairPartition.embed h e.symm.toEmbedding).fewer_colors d.toEmbedding,
    fun h => (h.embed e.toEmbedding).fewer_colors d.symm.toEmbedding⟩

/-- κ ↛ [μ]²_θ: every μ-sized set sees all colors on distinct pairs. -/
def AllColors (c : PairColoring V K) (μ : Cardinal.{u}) : Prop :=
  ∀ s : Set V, #s = μ → ∀ k, ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ c.color x y = k

theorem AllColors.not_partition [Nontrivial K] {c : PairColoring V K}
    (h : AllColors c μ) : ¬ PairPartition V K μ := by
  intro hp
  obtain ⟨s, k, hs, hm⟩ := hp c
  obtain ⟨l, hl⟩ := exists_ne k
  obtain ⟨x, hx, y, hy, hn, he⟩ := h s hs l
  exact hl (he.symm.trans (hm x hx y hy hn))

theorem AllColors.recolor {c : PairColoring V K} (h : AllColors c μ)
    {q : K → L} (hq : Function.Surjective q) : AllColors (c.recolor q) μ := by
  intro s hs l
  obtain ⟨k, rfl⟩ := hq l
  obtain ⟨x, hx, y, hy, hn, he⟩ := h s hs k
  exact ⟨x, hx, y, hy, hn, congrArg q he⟩

/-- Different target sizes for different colors. -/
def Asymmetric (V : Type u) {K : Type v} (sizes : K → Cardinal.{u}) : Prop :=
  ∀ c : PairColoring V K, ∃ s : Set V, ∃ k, #s = sizes k ∧ c.Monochromatic s k

theorem Asymmetric.mono {a b : K → Cardinal.{u}} (h : Asymmetric V a) (hle : b ≤ a) :
    Asymmetric V b := by
  intro c
  obtain ⟨s,k,hs,hm⟩ := h c
  obtain ⟨t,ht,he⟩ := le_mk_iff_exists_subset.mp ((hle k).trans hs.ge)
  exact ⟨t,k,he,hm.mono ht⟩

def Polarized (V W : Type u) (K : Type v) (μ ν : Cardinal.{u}) : Prop :=
  ∀ c : V → W → K, ∃ s : Set V, ∃ t : Set W, ∃ k,
    #s = μ ∧ #t = ν ∧ ∀ x ∈ s, ∀ y ∈ t, c x y = k

/-- First stabilize the entire row function, then its color on the second axis. -/
theorem polarized_of_small_rows {C : Type u} (hv : ℵ₀ ≤ #V) (hw : ℵ₀ ≤ #W)
    (hr : #(W → C) < (#V).ord.cof) (hc : #C < (#W).ord.cof) :
    Polarized V W C #V #W := by
  intro c
  obtain ⟨f,hf⟩ := full_size_fiber c hv hr
  obtain ⟨k,hk⟩ := full_size_fiber f hw hc
  exact ⟨_, _, k, hf, hk, fun x hx y hy => (congrFun (show c x = f from hx) y).trans hy⟩

/-- Values away from n-element subsets do not affect this relation. -/
def FiniteArrow (V : Type u) (K : Type v) (n : ℕ) (μ : Cardinal.{u}) : Prop :=
  ∀ c : Finset V → K, ∃ s : Set V, ∃ k, #s = μ ∧
    ∀ a : Finset V, a.card = n → (↑a : Set V) ⊆ s → c a = k

theorem FiniteArrow.thin {n} (h : FiniteArrow V K n μ) (hle : ν ≤ μ) :
    FiniteArrow V K n ν := by
  intro c
  obtain ⟨s,k,hs,hm⟩ := h c
  obtain ⟨t,ht,he⟩ := le_mk_iff_exists_subset.mp (hle.trans hs.ge)
  exact ⟨t,k,he,fun a ha hat => hm a ha (hat.trans ht)⟩

theorem finiteArrow_one {C : Type u} (hv : ℵ₀ ≤ #V) (hc : #C < (#V).ord.cof) :
    FiniteArrow V C 1 #V := by
  intro c
  obtain ⟨k, hk⟩ := full_size_fiber (fun x => c {x}) hv hc
  refine ⟨_, k, hk, fun a ha hs => ?_⟩
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp ha
  exact hs (Finset.mem_singleton_self x)

end InfinitaryCombinatorics
