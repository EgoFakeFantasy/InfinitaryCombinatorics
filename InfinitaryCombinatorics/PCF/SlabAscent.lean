import InfinitaryCombinatorics.PCF.SlabLaw

/-!
# A monotone system of genuine graph values below the missing slab scale

The lower end of the search is an arbitrary function on sites.
The extension V may depend on this function; the original site
ideal K and the ambient array a remain fixed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I A : Type u} {r : I → ℕ → A} {K : Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {τ ν : Cardinal.{u}} {d g : I → ℕ}

/-- `b d` is the least active label on the entire slab above
`d ⊔ floor`. A graph with that cofinality is chosen on a legal
extension `V d` of the site ideal. -/
structure SlabAscent (a : A → Cardinal.{u}) (r : I → ℕ → A) (K : Ideal I)
    (B : Cardinal.{u} → Set A) (τ : Cardinal.{u}) (b : (I → ℕ) → Cardinal.{u})
    (V : (I → ℕ) → Ideal I) (f : (I → ℕ) → I → ℕ) : Prop where
  basis : SlabBasis a r K B τ
  lower : ∀ d, b d < τ
  minimum : ∃ floor : I → ℕ, ∀ d, SlabMinimum K r B (d ⊔ floor) (b d)
  ultra : ∀ d, (V d).IsUltrafilterDual
  extendsSite : ∀ d, K.Le (V d)
  high : ∀ d, (V d).Eventually fun i => d i ≤ f d i
  visible : ∀ d, (heightLaw (V d) r (f d)).Eventually (B τ)
  realises : ∀ d, HasTrueCofinality (frame a (heightLaw (V d) r (f d))) (length (b d))

theorem SlabBasis.alternatives (h : SlabBasis a r K B τ) :
    (∃ d, HasTrueCofinality (frame a (heightSlab K r d)) (length τ)) ∨
    ∃ b V f, SlabAscent a r K B τ b V f := by
  classical
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨z,hz⟩ := heightSlab.profile (r := r) (Z := (B τ)ᶜ) (K := K)
    (fun V hv hl => V.eventually_mono (h.traps V hv hl).enter (by
      rintro i ⟨m,hm⟩
      exact ⟨m,fun n hn' hi => hi (hm n hn')⟩))
  choose b hlo hm using fun d => h.minimum hn (d ⊔ z)
  choose V f hv hl hg ht using fun d => (hm d).graph h
  refine ⟨b,V,f,h,hlo,⟨z,hm⟩,hv,hl,?_,?_,ht⟩
  · exact fun d => (V d).eventually_mono (hg d) fun _ hi => (le_max_left _ _).trans hi
  intro d
  exact heightSlab.graph (r := r) (hl d)
    ((V d).eventually_mono (hg d) fun _ hi => (le_max_right _ _).trans hi) _ hz

variable {b : (I → ℕ) → Cardinal.{u}} {V : (I → ℕ) → Ideal I} {f : (I → ℕ) → I → ℕ}

theorem SlabAscent.monotone (h : SlabAscent a r K B τ b V f)
    (hle : K.Eventually fun i => d i ≤ g i) : b d ≤ b g := by
  obtain ⟨z,hz⟩ := h.minimum
  exact (hz d).mono (hz g) (K.eventually_mono hle fun _ hi => max_le_max hi le_rfl)

theorem SlabAscent.grows (h : SlabAscent a r K B τ b V f) (d : I → ℕ) :
    ∃ g, b d < b g := by
  obtain ⟨g,hg⟩ := h.basis.low (h.lower d)
  refine ⟨d ⊔ g,lt_of_le_of_ne (h.monotone (K.eventually_of_forall
    fun i => le_max_left (d i) (g i))) ?_⟩
  intro e
  obtain ⟨z,hz⟩ := h.minimum
  apply (hz (d ⊔ g)).active
  rw [← e]
  exact heightSlab.mono (K.eventually_of_forall fun i =>
    (le_max_right (d i) (g i)).trans (le_max_left _ (z i))) _ hg

theorem SlabAscent.regular (h : SlabAscent a r K B τ b V f) (d : I → ℕ) :
    (b d).IsRegular := by
  obtain ⟨ν,hν,ht⟩ := ultra_tcf_indexed h.basis.regular
    ((h.ultra d).pushforward (fun i => r i (f d i)))
  exact unique_tcf _ ht (h.realises d) ▸ hν

end InfinitaryCombinatorics.PCF
