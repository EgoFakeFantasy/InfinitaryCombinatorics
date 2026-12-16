import InfinitaryCombinatorics.PCF.ProfileRectangle

/-!
# A varying entry in the budget, read by its own proper law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {I : Type u} {K : Ideal I} {l : I → Point δ} {t : I → ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {r : ℕ → ℕ} {h : Point δ → ℕ}
  {A : Point δ × ℕ → Cardinal.{u}} {B : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : ℕ → Point δ → Ordinal.{u}}

theorem ProfileTable.read (u : ProfileTable k i J g A B)
    (hw : ∀ ρ < k i, ∃ s, ∀ n > s, ρ < k (e n))
    (w : LeafCeiling Y Z i e x q h (ProfileEvent k i e r g A B))
    (hi : #I ≤ δ) (hp : K.IsProper)
    (hz : K.Eventually fun y => l y ∈ Z)
    (hf : ∀ j < i, K.Eventually fun y => j < l y)
    (ht : K.Eventually fun y => t y ≤ h (q (l y))) :
    ProfileReading k i r g K l t := by
  obtain ⟨hd,he⟩ := w.on_law hz hf
  let p (y : I) := (l y,t y)
  let f (y : I) := endpointCofs (g (t y)) (l y)
  have hr (y : I) := endpointCofs_regular (g (t y)) (l y)
  have ha (y : I) := u.matrix.regular (p y)
  have heq : K.Eventually fun y => f y = A (p y) :=
    K.eventually_mono (K.eventually_and he ht) fun _ hy => (hy.1 _ hy.2).1
  have hl (ρ) (hρ : ρ < k i) : K.Eventually fun y => ρ < (g (t y) (l y)).cof := by
    obtain ⟨s,hs⟩ := hw _ hρ
    apply K.eventually_mono (K.eventually_and (K.eventually_and he ht) (hd s))
    exact fun _ hy => (hs _ hy.2).trans (hy.1.1 _ hy.1.2).2.2.1
  have hv : FloorVisit (k i) A B K (r ∘ t) p := by
    refine ⟨hp,fun y => hi.trans_lt (u.size y),?_,?_⟩
    · intro ρ hρ
      apply K.eventually_mono (K.eventually_and (K.eventually_and he ht) (hl _ hρ))
      intro y hy
      obtain ⟨h₁,h₂,_⟩ := hy.1.1 _ hy.1.2
      exact hy.2.trans_eq (h₂.symm.trans h₁)
    exact K.eventually_mono (K.eventually_and he ht) fun _ hy => (hy.1 _ hy.2).2.2.2.2
  have hay (τ : Cardinal.{u}) : HasTrueCofinality (frame f K) (length τ) ↔
      HasTrueCofinality (frame (A ∘ p) K) (length τ) :=
    ⟨fun ht' => tcf_of_eventual_eq hr ha hp (true_length_regular hr hp ht') heq ht',
     fun ht' => tcf_of_eventual_eq ha hr hp (true_length_regular ha hp ht')
       (K.eventually_mono heq fun _ hy => hy.symm) ht'⟩
  refine ⟨?_,hl,fun τ => (hay τ).trans (hv.compare u.matrix),
    fun τ => (hay τ).trans (hv.read_iff u.matrix)⟩
  exact K.eventually_mono (K.eventually_and he ht) fun _ hy =>
    ⟨(hy.1 _ hy.2).2.1,(hy.1 _ hy.2).2.2.2.1⟩

end InfinitaryCombinatorics.PCF
