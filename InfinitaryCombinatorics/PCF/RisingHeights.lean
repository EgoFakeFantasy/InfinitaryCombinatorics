import InfinitaryCombinatorics.PCF.HeightCofinality

/-!
# Coherent height growth with strictly increasing values

Choose at a threshold the least still attainable value. The next
threshold beats both this particular choice and the bound on its
whole fibre. At limits use the actual cofinality modulo U. No
monotonicity of possible cofinalities in their factors is used.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {U : Ideal I} {θ : Cardinal.{u}}

/-- All targets are realized modulo the original site law. -/
theorem HeightCofinality.rising (ht : HeightCofinality U θ) (hu : U.IsUltrafilterDual)
    {R : (I → ℕ) → Cardinal.{u} → Prop}
    (hco : ∀ H : I → ℕ, ∃ g ν, R g ν ∧ U.Eventually fun i => H i < g i)
    (hskip : ∀ ν, ∃ d : I → ℕ, ∀ g, R g ν → ¬ U.Eventually fun i => d i < g i) :
    ∃ (f : Point θ → I → ℕ) (b : Point θ → Cardinal.{u}),
      HeightChain U θ f ∧ StrictMono b ∧ ∀ x, R (f x) (b x) := by
  classical
  obtain ⟨s,hs⟩ := ht.chain hu
  choose d hd using hskip
  let T (H : I → ℕ) := {ν | ∃ g, R g ν ∧ U.Eventually fun i => H i < g i}
  have hn (H) : (T H).Nonempty := by
    obtain ⟨g,ν,hg,h⟩ := hco H
    exact ⟨ν,g,hg,h⟩
  let m (H) := wellFounded_lt.min (T H) (hn H)
  choose g hg hgt using fun H =>
    show ∃ g, R g (m H) ∧ U.Eventually fun i => H i < g i from
      wellFounded_lt.min_mem (T H) (hn H)
  let bump (H : I → ℕ) (i : I) := max (g H i) (d (m H) i)
  have step (x : Point θ) (v : ∀ y, y < x → I → ℕ) :
      ∃ H : I → ℕ, s x ≤ H ∧ ∀ y h, U.Eventually fun i => bump (v y h) i < H i := by
    obtain ⟨G,hG⟩ := ht.bound hu (initial_small x) (fun y => bump (v y.val y.property))
    exact ⟨fun i => max (s x i) (G i),fun _ => le_max_left _ _,fun y h =>
      U.eventually_mono (hG ⟨y,h⟩) fun _ p => p.trans_le (le_max_right _ _)⟩
  let t : Point θ → I → ℕ := wellFounded_lt.fix fun x v => (step x v).choose
  have grow (x) : s x ≤ t x ∧ ∀ y < x, U.Eventually fun i => bump (t y) i < t x i := by
    have eq : t x = (step x (fun y _ => t y)).choose := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (step x (fun y _ => t y)).choose_spec
  have hb (x y : Point θ) (h : x < y) :
      U.Eventually (fun i => And (g (t x) i < g (t y) i)
        (d (m (t x)) i < g (t y) i)) := by
    apply U.eventually_mono (U.eventually_and ((grow y).2 x h) (hgt (t y)))
    exact fun _ p => max_lt_iff.mp (p.1.trans p.2)
  refine ⟨fun x => g (t x),fun x => m (t x),⟨fun x y h =>
    U.eventually_mono (hb x y h) fun _ p => p.1,?_⟩,?_,fun _ => hg _⟩
  · intro w
    obtain ⟨x,hx⟩ := hs.reaches w
    exact ⟨x,U.eventually_mono (U.eventually_and hx (hgt (t x))) fun i p =>
      (p.1.trans_le ((grow x).1 i)).trans p.2⟩
  intro x y h
  have hxy := hb x y h
  have hm : m (t y) ∈ T (t x) := ⟨_,hg (t y),
    U.eventually_mono (U.eventually_and (hgt (t x)) hxy) fun _ p => p.1.trans p.2.1⟩
  refine lt_of_le_of_ne (wellFounded_lt.min_le hm) ?_
  intro e
  have e' : m (t x) = m (t y) := e
  exact hd (m (t x)) _ (e'.symm ▸ hg (t y)) (U.eventually_mono hxy fun _ p => p.2)

end InfinitaryCombinatorics.PCF
