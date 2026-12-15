import InfinitaryCombinatorics.PCF.SlabAscent

/-!
# Recovering the terminal value from every dominating subfamily

The quantifier is over cofinal sets for the original partial order
modulo K. A cofinal set of values alone is not assumed to dominate
in the order on functions.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I A : Type u} {r : I → ℕ → A} {K : Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {τ ν : Cardinal.{u}} {d g : I → ℕ}

variable {b : (I → ℕ) → Cardinal.{u}} {V : (I → ℕ) → Ideal I} {f : (I → ℕ) → I → ℕ}
  {κ : Cardinal.{u}} {T : Set A}

theorem SlabAscent.captures (h : SlabAscent a r K B τ b V f)
    (hk : ℵ₀ ≤ κ) (hp : ∀ x, κ < a x) (hT : #T ≤ κ)
    (ht : K.Eventually fun i => ∀ n, r i n ∈ T)
    (S : Set (I → ℕ)) (hc : ∀ d : I → ℕ, ∃ g ∈ S, K.Eventually fun i => d i ≤ g i) :
    SmallOn b κ S τ := by
  let W (d : I → ℕ) := {g ∈ S | K.Eventually fun i => d i ≤ g i}
  let U (d) := heightLaw (V d) r (f d)
  have hw (d) : (W d).Nonempty := by
    obtain ⟨g,hg,hle⟩ := hc d
    exact ⟨g,hg,hle⟩
  have hd (x y) : ∃ z, W z ⊆ W x ∩ W y :=
    ⟨x ⊔ y,fun _ p => ⟨⟨p.1,K.eventually_mono p.2 fun _ hi => (le_max_left _ _).trans hi⟩,
      p.1,K.eventually_mono p.2 fun _ hi => (le_max_right _ _).trans hi⟩⟩
  have hl (ν) (hν : ν < τ) : ∃ d, ∀ g ∈ W d, (U g).Small (B ν) := by
    obtain ⟨d,hd'⟩ := h.basis.low hν
    exact ⟨d,fun g hg => heightSlab.graph (h.extendsSite g) (h.high g) _
      (heightSlab.mono hg.2 _ hd')⟩
  have hu (d) : (U d).Eventually T :=
    (V d).eventually_mono (P := fun i => ∀ n, r i n ∈ T)
      (h.extendsSite d _ ht) fun _ hi => hi _
  exact (smallOn_of_generator_limit W hw hd hk hT h.basis.regular hp h.basis.prog
    h.basis.generates (V := U) (fun d => (h.ultra d).pushforward _)
    h.realises hu h.visible hl (fun _ => 0)).mono fun _ hi => hi.1

end InfinitaryCombinatorics.PCF
