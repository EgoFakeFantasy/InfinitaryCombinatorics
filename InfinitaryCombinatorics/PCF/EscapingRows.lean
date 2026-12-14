import InfinitaryCombinatorics.PCF.ExactGluing
import InfinitaryCombinatorics.Invariants.Cofinality

/-!
# Local exact bounds with escaping rows

Lambie-Hanson, *Good and bad points in scales*, §7, Lemma 7.3.
The construction works at 𝔟 itself, without assuming 𝔟 = ℵ₁.
There is no need for a dominating scale. Moreover the conclusion
holds on every mod-finite upper bound of the pieces.
-/

namespace InfinitaryCombinatorics.PCF
namespace OrdinalProduct
open Cardinal Set PcfProject Invariants
variable {A : ℕ → Set ℕ} {B : Set ℕ} {v w : ℕ → ℕ}

/-- A prescribed list of 𝔟 many functions can be enlarged pointwise
to a strictly increasing sequence modulo finite. -/
theorem increasing_envelope (r : Point boundingNumber → ℕ → ℕ) :
    ∃ u : Point boundingNumber → ℕ → ℕ, (∀ x n, r x n < u x n) ∧
      ∀ ⦃x y⦄, x < y → ∃ k, ∀ n ≥ k, u x n < u y n := by
  have step (y : Point boundingNumber) (f : ∀ x, x < y → ℕ → ℕ) :
      ∃ g : ℕ → ℕ, (∀ n, r y n < g n) ∧
        ∀ x (h : x < y), ∃ k, ∀ n ≥ k, f x h n < g n := by
    obtain ⟨g,hg⟩ := Cichon.bound_family (initial_small y) (fun x => f x.val x.property)
    refine ⟨fun n => max (g n) (r y n) + 1,fun n => Nat.lt_succ_of_le (le_max_right ..),?_⟩
    intro x h
    obtain ⟨k,hk⟩ := hg ⟨x,h⟩
    exact ⟨k,fun n hn => Nat.lt_succ_of_le ((hk n hn).trans (le_max_left ..))⟩
  let u : Point boundingNumber → ℕ → ℕ :=
    WellFounded.fix wellFounded_lt (fun y f => (step y f).choose)
  have eq (y) : u y = (step y (fun x _ => u x)).choose := WellFounded.fix_eq _ _ _
  refine ⟨u,fun x => ?_,fun {x y} h => ?_⟩
  · rw [eq x]
    exact (step _ _).choose_spec.1
  rw [eq y]
  exact (step y (fun x _ => u x)).choose_spec.2 x h

theorem unbounded_envelope :
    ∃ u : Point boundingNumber → ℕ → ℕ,
      (∀ ⦃x y⦄, x < y → EventuallyLE (u x) (u y)) ∧
      ∀ v : ℕ → ℕ, ∃ x, ¬ EventuallyLE (u x) v := by
  obtain ⟨F,hF,hb⟩ := csInf_mem unboundedCardinals_nonempty
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType boundingNumber).trans hb.symm)
  obtain ⟨u,hu,hm⟩ := increasing_envelope fun x => (e x).val
  refine ⟨u,fun {_ _} h => ?_,fun v => ?_⟩
  · obtain ⟨k,hk⟩ := hm h
    exact ⟨k,fun n hn => (hk n hn).le⟩
  by_contra! h
  apply hF
  refine ⟨v,fun f hf => ?_⟩
  obtain ⟨x,hx⟩ := e.surjective ⟨f,hf⟩
  obtain ⟨k,hk⟩ := h x
  refine ⟨k,fun n hn => ?_⟩
  have ha := hu x n
  rw [hx] at ha
  exact ha.le.trans (hk n hn)

/-- Take a finite prefix of the new part of each piece. -/
def fronts (A : ℕ → Set ℕ) (v : ℕ → ℕ) : Set ℕ :=
  {i | ∃ n, i ∈ A (n+1) \ A n ∧ i ≤ v n}

theorem fronts_mono (A : ℕ → Set ℕ) (h : EventuallyLE v w) :
    (fronts A v \ fronts A w).Finite := by
  obtain ⟨k,hk⟩ := h
  apply (finite_lt_nat ((Finset.range k).sup v + 1)).subset
  rintro i ⟨⟨n,ha,hv⟩,hw⟩
  have hn : n < k := lt_of_not_ge fun he => hw ⟨n,ha,hv.trans (hk n he)⟩
  exact Nat.lt_succ_of_le (hv.trans (Finset.le_sup (Finset.mem_range.mpr hn)))

theorem fronts_local (ha : Monotone A) (v : ℕ → ℕ) (k : ℕ) :
    (fronts A v ∩ A k).Finite := by
  apply (finite_lt_nat ((Finset.range k).sup v + 1)).subset
  rintro i ⟨⟨n,h,hv⟩,hi⟩
  have hn : n < k := lt_of_not_ge fun he => h.2 (ha he hi)
  exact Nat.lt_succ_of_le (hv.trans (Finset.le_sup (Finset.mem_range.mpr hn)))

theorem fronts_escape {X : Type} {u : X → ℕ → ℕ}
    (hd : ∀ n, (A (n+1) \ A n).Infinite)
    (hu : ∀ v : ℕ → ℕ, ∃ x, ¬ EventuallyLE (u x) v) (hb : ∀ n, (A n \ B).Finite) :
    ∃ x, (fronts A (u x) ∩ B).Infinite := by
  choose v hv hvn using fun n => infinite_tail_point ((hd n).diff (hb (n+1))) n
  obtain ⟨x,hx⟩ := hu v
  refine ⟨x,fun hf => hx ?_⟩
  obtain ⟨k,hk⟩ := hf.exists_le
  refine ⟨k+1,fun n hn => le_of_not_gt fun h => ?_⟩
  have hB : v n ∈ B := by
    by_contra hm
    exact (hv n).2 ⟨(hv n).1.1,hm⟩
  exact hn.not_gt (Nat.lt_succ_of_le ((hvn n).trans (hk (v n) ⟨⟨n,(hv n).1,h.le⟩,hB⟩)))

/-- If every function with the local values fails to be an upper
bound, uniqueness rules out *any* exact upper bound on the larger set. -/
theorem not_exact_of_local {X : Type} [Nonempty X] {f : X → ℕ → Ordinal.{0}}
    {g : ℕ → Ordinal.{0}} (he : ∀ n, ExactUpper (onSet (A n)) f g)
    (hb : ∀ n, (A n \ B).Finite)
    (hn : ∀ h, (∀ n, (onSet (A n)).Eventually fun i => h i = g i) →
      ¬ Upper (onSet B) f h) : ¬ ∃ h, ExactUpper (onSet B) f h := by
  rintro ⟨h,hh⟩
  exact hn h (fun n => (hh.mono (onSet_anti_modFin (hb n))).unique (he n)) hh.1

/-- Strict increase survives switching to a higher block of ordinals
on an almost increasing family of sets. -/
theorem UniformLadder.switch {θ : Cardinal.{0}} {g : ℕ → Ordinal.{0}}
    {q : Point θ → ℕ → Ordinal.{0}} (hq : UniformLadder g q) {X : Point θ → Set ℕ}
    (hx : ∀ ⦃x y⦄, x < y → (X x \ X y).Finite) [∀ x i, Decidable (i ∈ X x)] :
    Increasing (onSet univ)
      (fun x i => if i ∈ X x then g i + q x i else q x i) := by
  intro x y h
  apply (hx h).subset
  rintro i ⟨hi,-⟩
  have ht : q x i < q y i := hq.increasing i h
  dsimp only at hi
  by_cases hy : i ∈ X y
  · apply False.elim
    apply hi
    rw [if_pos hy]
    split
    · exact add_lt_add_right ht _
    exact ht.trans_le le_add_self
  refine ⟨?_,hy⟩
  by_contra ha
  exact hi (by rw [if_neg ha,if_neg hy]; exact ht)

/-- The escaping-row obstruction at λ = 𝔟. The bound on every
piece is the very same constant, of cofinality λ. Even changing it
on locally finite sets cannot make it an upper bound on a common
mod-finite cover. The cover need not be one of the diagonal sets. -/
theorem escaping_rows (ha : Monotone A) (hd : ∀ n, (A (n+1) \ A n).Infinite) :
    ∃ f : Point boundingNumber → ℕ → Ordinal.{0}, Increasing (onSet univ) f ∧
      (∀ n, UniformExact (A n) f (fun _ => boundingNumber.ord) boundingNumber) ∧
      ∀ B : Set ℕ, (∀ n, (A n \ B).Finite) →
        (∀ g, (∀ n, (onSet (A n)).Eventually fun i => g i = boundingNumber.ord) →
          ¬ Upper (onSet B) f g) ∧ ¬ ∃ g, ExactUpper (onSet B) f g := by
  classical
  have hr := boundingNumber_regular
  letI := point_nonempty hr
  let g := fun _ : ℕ => boundingNumber.ord
  obtain ⟨q,hq⟩ := uniform_ladder (g := g) hr (fun _ => hr.cof_ord)
  obtain ⟨u,hm,hu⟩ := unbounded_envelope
  let X x := fronts A (u x)
  let f (x : Point boundingNumber) (i : ℕ) := if i ∈ X x then g i + q x i else q x i
  have he (n : ℕ) : ExactUpper (onSet (A n)) f g := by
    apply (hq.exact hr (mk_nat.trans_lt aleph0_lt_boundingNumber) _).congr_family
    intro x
    apply (fronts_local ha (u x) n).subset
    rintro i ⟨hi,hi'⟩
    refine ⟨?_,hi'⟩
    by_contra h
    exact hi (if_neg h).symm
  refine ⟨f,hq.switch (X := X) (fun {_ _} h => fronts_mono A (hm h)),
    fun n => ⟨he n,fun _ _ => hr.cof_ord⟩,fun B hb => ?_⟩
  suffices hn : ∀ t, (∀ n, (onSet (A n)).Eventually fun i => t i = g i) →
      ¬ Upper (onSet B) f t from ⟨hn,not_exact_of_local he hb hn⟩
  intro t ht ht'
  let B' := B ∩ {i | t i = g i}
  have hb' (n) : (A n \ B').Finite := by
    have heq : Set.Finite {i | ¬ t i = g i ∧ i ∈ A n} := ht n
    apply ((hb n).union heq).subset
    rintro i ⟨hi,hi'⟩
    by_cases h : i ∈ B
    · exact Or.inr ⟨fun H => hi' ⟨h,H⟩,hi⟩
    exact Or.inl ⟨hi,h⟩
  obtain ⟨x,hx⟩ := fronts_escape hd hu hb'
  have hf : Set.Finite {i | ¬ f x i < t i ∧ i ∈ B} := ht' x
  apply hx
  apply hf.subset
  rintro i ⟨hi,hiB,heq⟩
  refine ⟨?_,hiB⟩
  change t i = g i at heq
  unfold f
  rw [if_pos hi,heq]
  exact not_lt_of_ge le_self_add

/-- Lambie-Hanson 7.3 in the diagonal notation. -/
theorem escaping_rows_alephOne (h : boundingNumber = ℵ₁) (ha : Monotone A)
    (hd : ∀ n, (A (n+1) \ A n).Infinite) :
    ∃ f : Point ℵ₁ → ℕ → Ordinal.{0}, Increasing (onSet univ) f ∧
      (∀ n, UniformExact (A n) f (fun _ => (ℵ₁).ord) ℵ₁) ∧
      ∀ σ, (∀ g, (∀ n, (onSet (A n)).Eventually fun i => g i = (ℵ₁).ord) →
        ¬ Upper (onSet (diagonalSet A σ)) f g) ∧
        ¬ ∃ g, ExactUpper (onSet (diagonalSet A σ)) f g := by
  rw [← h]
  obtain ⟨f,hf,he,hn⟩ := escaping_rows ha hd
  exact ⟨f,hf,he,fun σ => hn _ (diagonalSet_covers A σ)⟩

end OrdinalProduct
end InfinitaryCombinatorics.PCF
