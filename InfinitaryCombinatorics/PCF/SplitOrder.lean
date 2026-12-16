import InfinitaryCombinatorics.PCF.LowCutTransfer

/-!
# Cofinal reflection for an actual strict-product map
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {K : Ideal X}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}} {Φ : Section a → Section b}
  {E : Set I} {D : I → Ideal X} {π : X → I} {τ : Cardinal.{u}}

/-- Order on sections modulo the two ideals is both preserved and
reflected. We require actual strict cofinality of the image. -/
structure SplitOrder (J : Ideal I) (K : Ideal X) (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (Φ : Section a → Section b) : Prop where
  strict : ∀ y z, (J.Eventually fun i => y i < z i) ↔ K.Eventually fun j => Φ y j < Φ z j
  cofinal : ∀ z : Section b, ∃ y, K.Eventually fun j => z j < Φ y j

/-- Leave space for a return to the given scale after every
cofinal approximation in the image. -/
theorem split_order_skip (ht : τ.IsRegular) (d : Point τ → Point τ) :
    ∃ f : Point τ → Point τ, (∀ i, i < f i) ∧ ∀ i j, i < j → d (f i) < f j := by
  letI := Cardinal.noMaxOrder ht.aleph0_le
  have step (i : Point τ) (v : ∀ j, j < i → Point τ) :
      ∃ t, i < t ∧ ∀ j (h : j < i), d (v j h) < t := by
    obtain ⟨y,hy⟩ := strict_bound ht (initial_small i) (fun j => d (v j.val j.property))
    obtain ⟨z,hz⟩ := exists_gt (max i y)
    exact ⟨z,(max_lt_iff.mp hz).1,fun j h => (hy ⟨j,h⟩).trans (max_lt_iff.mp hz).2⟩
  let f : Point τ → Point τ := WellFounded.fix wellFounded_lt (fun i v => (step i v).choose)
  have spec (i) : i < f i ∧ ∀ j < i, d (f j) < f i := by
    have he : f i = (step i (fun j _ => f j)).choose := WellFounded.fix_eq _ _ _
    rw [he]
    exact (step i _).choose_spec
  exact ⟨f,fun i => (spec i).1,fun i j h => (spec j).2 i h⟩

end InfinitaryCombinatorics.PCF
