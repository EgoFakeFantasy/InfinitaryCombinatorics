import InfinitaryCombinatorics.PCF.LocalExact
import InfinitaryCombinatorics.Invariants.CategoryBounds

/-!
# Gluing local exact bounds

Lambie-Hanson, *Good and bad points in scales*, Lemma 7.1.
We compute modulo finite subsets on the actual restrictions of the
given sequence. We find one diagonal set for both comparisons, even
when the union of the given sets is a proper subset of ℕ.
-/

namespace InfinitaryCombinatorics.PCF
namespace OrdinalProduct
open Set Cardinal PcfProject Invariants
variable {S T : Set ℕ} {A : ℕ → Set ℕ} {σ τ : ℕ → ℕ} {θ : Cardinal.{0}}
  {X : Type} {f : X → ℕ → Ordinal.{0}} {g : ℕ → Ordinal.{0}}

/-- Comparison on `S` modulo finite subsets. -/
def onSet (S : Set ℕ) : Ideal ℕ := (Ideal.finiteSet ℕ).localize (· ∈ S)

theorem onSet_eventually_iff {P : ℕ → Prop} :
    (onSet S).Eventually P ↔ ∃ k, ∀ i ≥ k, i ∈ S → P i := by
  change Set.Finite {i | ¬ P i ∧ i ∈ S} ↔ _
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h.exists_le
    exact ⟨k+1,fun i hi his => Classical.byContradiction fun h => hi.not_gt (Nat.lt_succ_of_le (hk i ⟨h,his⟩))⟩
  rintro ⟨k,hk⟩
  exact (finite_lt_nat k).subset fun i hi => lt_of_not_ge fun h => hi.1 (hk i h hi.2)

theorem onSet_anti (h : S ⊆ T) : (onSet T).Le (onSet S) :=
  fun _ hs => (Ideal.finiteSet ℕ).subset_small hs fun _ p => ⟨p.1,h p.2⟩

theorem onSet_anti_modFin (h : (S \ T).Finite) : (onSet T).Le (onSet S) := by
  intro U hU
  change Set.Finite {i | U i ∧ i ∈ T} at hU
  change Set.Finite {i | U i ∧ i ∈ S}
  exact (hU.union h).subset fun i p => by
    by_cases hi : i ∈ T
    · exact Or.inl ⟨p.1,hi⟩
    exact Or.inr ⟨p.2,hi⟩

/-- An exact upper bound of cofinality `θ` at each coordinate of `S`. -/
def UniformExact (S : Set ℕ) (f : X → ℕ → Ordinal.{0}) (g : ℕ → Ordinal.{0})
    (θ : Cardinal.{0}) : Prop :=
  ExactUpper (onSet S) f g ∧ ∀ i ∈ S, (g i).cof = θ

/-- Overlap uniqueness lets us choose each coordinate from its *first*
appearance. This step requires no assumption on 𝔟 or 𝔡. -/
theorem glue_uniform [Nonempty X] (hr : θ.IsRegular)
    (he : ∀ n, ∃ g, UniformExact (A n) f g θ) :
    ∃ g, (∀ i, (g i).cof = θ) ∧ ∀ n, ExactUpper (onSet (A n)) f g := by
  classical
  choose p hp using he
  let g (i : ℕ) := if h : ∃ n, i ∈ A n then p (Nat.find h) i else θ.ord
  refine ⟨g,fun i => ?_,fun n => ?_⟩
  · unfold g
    split
    · rename_i h
      exact (hp _).2 i (Nat.find_spec h)
    exact hr.cof_ord
  have agree (m : ℕ) : ∃ k, ∀ i ≥ k, i ∈ A n ∩ A m → p n i = p m i :=
    onSet_eventually_iff.mp
      (((hp n).1.mono (onSet_anti inter_subset_left)).unique
        ((hp m).1.mono (onSet_anti inter_subset_right)))
  choose k hk using agree
  apply (hp n).1.congr
  refine onSet_eventually_iff.mpr ⟨(Finset.range (n+1)).sup k,fun i hi hiA => ?_⟩
  have hx : ∃ m, i ∈ A m := ⟨n,hiA⟩
  have hm := Nat.find_min' hx hiA
  simp only [g,dif_pos hx]
  exact hk _ i ((Finset.le_sup (f := k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans hi)
    ⟨hiA,Nat.find_spec hx⟩

/-- Discard an independently chosen finite prefix of each set. -/
def diagonalSet (A : ℕ → Set ℕ) (σ : ℕ → ℕ) : Set ℕ :=
  {i | ∃ n, i ∈ A n ∧ σ n ≤ i}

theorem diagonalSet_subset (A : ℕ → Set ℕ) (σ : ℕ → ℕ) :
    diagonalSet A σ ⊆ ⋃ n, A n := by
  rintro i ⟨n,h,_⟩
  exact mem_iUnion.mpr ⟨n,h⟩

theorem diagonalSet_covers (A : ℕ → Set ℕ) (σ : ℕ → ℕ) (n : ℕ) :
    (A n \ diagonalSet A σ).Finite :=
  (finite_lt_nat (σ n)).subset fun _ hi => lt_of_not_ge fun h => hi.2 ⟨n,hi.1,h⟩

theorem diagonalSet_anti (A : ℕ → Set ℕ) (h : EventuallyLE σ τ) :
    (diagonalSet A τ \ diagonalSet A σ).Finite := by
  obtain ⟨N,hN⟩ := h
  apply (finite_lt_nat ((Finset.range N).sup σ)).subset
  rintro i ⟨⟨n,hi,hn⟩,hd⟩
  have hs := lt_of_not_ge fun h => hd ⟨n,hi,h⟩
  have hn' : n < N := lt_of_not_ge fun h => hs.not_ge ((hN _ h).trans hn)
  exact hs.trans_le (Finset.le_sup (f := σ) (Finset.mem_range.mpr hn'))

theorem diagonalSet_refines {B : Set ℕ} (h : ∀ n, (A n \ B).Finite) :
    ∃ σ, diagonalSet A σ ⊆ B := by
  choose k hk using fun n => (h n).exists_le
  refine ⟨fun n => k n + 1,?_⟩
  rintro i ⟨n,hi,hk'⟩
  exact Classical.byContradiction fun hn => hk'.not_gt (Nat.lt_succ_of_le (hk n i ⟨hi,hn⟩))

/-- The same diagonal works for cofinally many indices, not merely
an infinite set of indices. -/
theorem diagonal_uniform (hr : θ.IsRegular) (hb : θ < boundingNumber ∨ dominatingNumber < θ)
    (A : ℕ → Set ℕ) (P : Point θ → ℕ → Prop)
    (h : ∀ x n, (onSet (A n)).Eventually (P x)) :
    ∃ σ, IsCofinal {x | (onSet (diagonalSet A σ)).Eventually (P x)} := by
  choose k hk using fun x n => onSet_eventually_iff.mp (h x n)
  have step {x : Point θ} {σ} (hx : EventuallyLE (k x) σ) :
      (onSet (diagonalSet A σ)).Eventually (P x) := by
    apply onSet_anti_modFin (diagonalSet_anti A hx) _
    exact onSet_eventually_iff.mpr ⟨0,by
      rintro i _ ⟨n,hi,hk'⟩
      exact hk x n i hk' hi⟩
  rcases hb with h | h
  · obtain ⟨σ,hσ⟩ := Cichon.bound_family ((mk_ord_toType θ).trans_lt h) k
    exact ⟨σ,fun x => ⟨x,step (hσ x),le_rfl⟩⟩
  obtain ⟨D,hd,hD⟩ := exists_minimum_dominating
  let s (σ : D) := {x | (onSet (diagonalSet A σ.val)).Eventually (P x)}
  have hu : IsCofinal (⋃ σ, s σ) := by
    intro x
    obtain ⟨σ,hσ,hx⟩ := hd (k x)
    exact ⟨x,mem_iUnion.mpr ⟨⟨σ,hσ⟩,step hx⟩,le_rfl⟩
  obtain ⟨σ,hσ⟩ := isCofinal_of_isCofinal_iUnion hu
    (hD.trans_lt (h.trans_eq ((Ordinal.cof_toType _).trans hr.cof_ord).symm))
  exact ⟨σ,hσ⟩

variable {r s : Point θ → ℕ → Ordinal.{0}}

theorem Increasing.restrict (h : Increasing (onSet T) r) (hS : S ⊆ T) :
    Increasing (onSet S) r :=
  fun {_ _} hxy => onSet_anti hS _ (h hxy)

/-- First choose a single *rung* for all restrictions of a given row.
The finite error sets still depend on the restriction. -/
theorem Increasing.dominate_locally (hs : Increasing (onSet (⋃ n, A n)) s)
    (hr : θ.IsRegular) (hω : ℵ₀ < θ)
    (h : ∀ x n, ∃ y, LtMod (onSet (A n)) (r x) (s y)) :
    ∀ x, ∃ y, ∀ n, LtMod (onSet (A n)) (r x) (s y) := by
  intro x
  choose z hz using h x
  obtain ⟨y,hy⟩ := strict_bound hr (mk_nat.trans_lt hω) z
  exact ⟨y,fun n => (hz n).trans (hs.restrict (subset_iUnion A n) (hy n))⟩

/-- Simultaneous gluing of both directions of strict interleaving.
There is no nestedness requirement on the pieces. -/
theorem interleave_diagonal (hr : θ.IsRegular) (hω : ℵ₀ < θ)
    (hb : θ < boundingNumber ∨ dominatingNumber < θ)
    (h₁ : Increasing (onSet (⋃ n, A n)) r) (h₂ : Increasing (onSet (⋃ n, A n)) s)
    (h : ∀ n, Interleaved (onSet (A n)) r s) :
    ∃ σ, Interleaved (onSet (diagonalSet A σ)) r s := by
  choose u hu using h₂.dominate_locally hr hω (r := r) (fun x n => (h n).1 x)
  choose v hv using h₁.dominate_locally hr hω (r := s) (fun x n => (h n).2 x)
  let P (x : Point θ) (i : ℕ) := r x i < s (u x) i ∧ s x i < r (v x) i
  obtain ⟨σ,hσ⟩ := diagonal_uniform hr hb A P fun x n =>
    (onSet (A n)).eventually_and (hu x n) (hv x n)
  let J := onSet (diagonalSet A σ)
  letI := Cardinal.noMaxOrder hr.aleph0_le
  have step (x : Point θ) : ∃ y > x, J.Eventually (P y) := by
    obtain ⟨t,ht⟩ := exists_gt x
    obtain ⟨y,hy,hle⟩ := hσ t
    exact ⟨y,ht.trans_le hle,hy⟩
  refine ⟨σ,fun x => ?_,fun x => ?_⟩
  · obtain ⟨y,hy,hp⟩ := step x
    exact ⟨u y,(h₁.restrict (diagonalSet_subset A σ) hy).trans
      (J.eventually_mono hp fun _ z => z.1)⟩
  obtain ⟨y,hy,hp⟩ := step x
  exact ⟨v y,(h₂.restrict (diagonalSet_subset A σ) hy).trans
    (J.eventually_mono hp fun _ z => z.2)⟩

/-- Lambie-Hanson, Lemma 7.1, with arbitrary countably many pieces and
a diagonal witness. The local bounds need not agree on every coordinate. -/
theorem exact_diagonal (hr : θ.IsRegular) (hω : ℵ₀ < θ)
    (hb : θ < boundingNumber ∨ dominatingNumber < θ)
    (h : Increasing (onSet (⋃ n, A n)) r)
    (he : ∀ n, ∃ g, UniformExact (A n) r g θ) :
    ∃ σ g, UniformExact (diagonalSet A σ) r g θ := by
  letI := point_nonempty hr
  obtain ⟨g,hg,hl⟩ := glue_uniform hr he
  obtain ⟨q,hq⟩ := uniform_ladder hr hg
  have heq := hq.exact hr (mk_nat.trans_lt hω)
  have hq' : Increasing (onSet (⋃ n, A n)) q :=
    fun {_ _} hxy => (onSet _).eventually_of_forall fun i => hq.increasing i hxy
  obtain ⟨σ,hσ⟩ := interleave_diagonal hr hω hb h hq' fun n =>
    (heq _).iff_interleaved.mp (hl n)
  exact ⟨σ,g,(heq _).iff_interleaved.mpr hσ,fun i _ => hg i⟩

/-- The unrestricted conclusion with the original, unthinned pieces.
This is the form where one chooses the amalgamating set last. -/
theorem glue_exact (hr : θ.IsRegular) (hω : ℵ₀ < θ)
    (hb : θ < boundingNumber ∨ dominatingNumber < θ)
    (h : Increasing (onSet (⋃ n, A n)) r)
    (he : ∀ n, ∃ g, UniformExact (A n) r g θ) :
    ∃ B ⊆ ⋃ n, A n, (∀ n, (A n \ B).Finite) ∧ ∃ g, UniformExact B r g θ := by
  obtain ⟨σ,g,hg⟩ := exact_diagonal hr hω hb h he
  exact ⟨_,diagonalSet_subset A σ,diagonalSet_covers A σ,g,hg⟩

/-- No information is lost by restricting the search to diagonal sets. -/
theorem glue_exact_iff_diagonal [Nonempty X] :
    (∃ B ⊆ ⋃ n, A n, (∀ n, (A n \ B).Finite) ∧ ∃ g, UniformExact B f g θ) ↔
      ∃ σ g, UniformExact (diagonalSet A σ) f g θ := by
  constructor
  · rintro ⟨B,_,h,g,hg,hc⟩
    obtain ⟨σ,hσ⟩ := diagonalSet_refines h
    exact ⟨σ,g,hg.mono (onSet_anti hσ),fun i hi => hc i (hσ hi)⟩
  rintro ⟨σ,g,hg⟩
  exact ⟨_,diagonalSet_subset A σ,diagonalSet_covers A σ,g,hg⟩

/-- When a fixed candidate fails on every diagonal, one of the two
obstruction types works on *every* diagonal. Its witnessing index may
depend on the diagonal. No bound on 𝔟 or 𝔡 is needed here. -/
theorem diagonal_obstructions (hr : θ.IsRegular) (hω : ℵ₀ < θ)
    (hq : UniformLadder g s) :
    (∀ σ, ¬ ExactUpper (onSet (diagonalSet A σ)) f g) ↔
      (∀ σ, ∃ x, ¬ LtMod (onSet (diagonalSet A σ)) (f x) g) ∨
        ∀ σ, ∃ y, ∀ x, ¬ LtMod (onSet (diagonalSet A σ)) (s y) (f x) := by
  have hf := fun σ => hq.obstructions (f := f) (J := onSet (diagonalSet A σ)) hr
    (mk_nat.trans_lt hω)
  constructor
  · intro h
    by_contra! hn
    obtain ⟨⟨σ,hσ⟩,⟨τ,hτ⟩⟩ := hn
    let m := fun n => max (σ n) (τ n)
    rcases (hf m).mp (h m) with ⟨x,hx⟩ | ⟨y,hy⟩
    · exact hx (onSet_anti_modFin (diagonalSet_anti A
        (show EventuallyLE σ m from ⟨0,fun _ _ => le_max_left _ _⟩)) _ (hσ x))
    obtain ⟨x,hx⟩ := hτ y
    exact hy x (onSet_anti_modFin (diagonalSet_anti A
      (show EventuallyLE τ m from ⟨0,fun _ _ => le_max_right _ _⟩)) _ hx)
  rintro (h|h) σ
  · exact (hf σ).mpr (.inl (h σ))
  exact (hf σ).mpr (.inr (h σ))

end OrdinalProduct

end InfinitaryCombinatorics.PCF
