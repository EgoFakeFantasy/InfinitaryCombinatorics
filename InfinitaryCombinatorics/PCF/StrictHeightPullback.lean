import InfinitaryCombinatorics.PCF.SlalomCoupling
import InfinitaryCombinatorics.PCF.StrictPacketGraph

/-!
# Reading sites from heights without losing the chosen label

Unlike a general height graph, a graph injective on one large
support determines a free ultrafilter on heights with a two-way
inverse on large sets. Neither direction uses a new label.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {C Z : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {W : Ideal I}
  {H : I → Set ℕ} {h : I → ℕ}

/-- Exact inverse on large sets; the height ultrafilter is literally
the pushforward by the specified height function. -/
theorem SinglePacketGraph.inverse (hg : SinglePacketGraph k F p W H τ h)
    (hm : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hz : W.Eventually Z) (hi : Set.InjOn h Z) :
    ∃ r : ℕ → I, (W.pushforward h).IsUltrafilterDual ∧
      (∀ m : ℕ, (W.pushforward h).Eventually fun n => m ≤ n) ∧
      (W.pushforward h).pushforward r = W ∧
      (W.Eventually fun i => r (h i) = i) ∧
      (W.pushforward h).Eventually fun n =>
        h (r n) = n ∧ n ∈ H (r n) ∧ p (r n) n ∈ F n := by
  classical
  have hne : Z.Nonempty := by
    by_contra hn
    exact hg.ultra.1.not_eventually_of_forall_not (fun i h => hn ⟨i,h⟩) hz
  letI := hne.to_subtype
  let f : Z → ℕ := fun z => h z.val
  have hf : Function.Injective f := fun i j e =>
    Subtype.ext (hi i.property j.property e)
  let r : ℕ → I := fun n => (Function.invFun f n).val
  have hr : W.Eventually fun i => r (h i) = i :=
    W.eventually_mono hz fun i hx =>
      congrArg Subtype.val (Function.leftInverse_invFun hf ⟨i,hx⟩)
  refine ⟨r,hg.ultra.pushforward h,hg.diverges hm hk hp,?_,hr,?_⟩
  · apply coupling_marginal ((hg.ultra.pushforward h).pushforward r).1 hg.ultra
    intro A ha
    apply W.subset_small (W.union_small ha hr)
    intro i he
    by_cases ht : r (h i) = i
    · exact Or.inl (show A i by simpa only [ht] using he)
    exact Or.inr ht
  apply W.eventually_mono (W.eventually_and hr hg.entry)
  rintro i ⟨e,he⟩
  rw [e]
  exact ⟨rfl,he⟩

/-- On an already specified ladder the ranking can be its original
enumeration. Both site and height laws then come from one free law
on ladder positions. -/
theorem FinitePacketMap.ladder_graph (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hn : τ ∉ range (fun i => Order.succ (omegaStep (k i))))
    (e : ℕ → I) (hi : Function.Injective e) (he : U.Eventually (range e))
    (L : ℕ → Set ℕ) (hl : ∀ m, IsCofinal (L m)) :
    ∃ (g : ℕ → ℕ) (D : Ideal ℕ), StrictMono g ∧ (∀ n, g n ∈ L n) ∧
      D.IsUltrafilterDual ∧ (∀ m, D.Eventually fun n => m < n) ∧
      (D.Eventually fun n => e n ∈ C) ∧
      SinglePacketGraph k F p (D.pushforward e) (L ∘ Function.invFun e) τ
        (g ∘ Function.invFun e) := by
  classical
  let d := Function.invFun e
  have hd (m) : d (e m) = m := Function.leftInverse_invFun hi m
  have hd' : Set.InjOn d (range e) := by
    rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩ eq
    rw [hd,hd] at eq
    exact congrArg e eq
  obtain ⟨g,V,hg,hg',hv,hs⟩ := h.strict_graph hk hp hw hB hu hc ht hn he d hd' L hl
  let D := V.pushforward d
  have he' : V.Eventually fun i => e (d i) = i := by
    apply V.eventually_mono hv
    rintro _ ⟨_,m,rfl⟩
    exact congrArg e (hd m)
  have eq : D.pushforward e = V := by
    apply coupling_marginal ((hs.ultra.pushforward d).pushforward e).1 hs.ultra
    intro A ha
    apply V.subset_small (V.union_small ha he')
    intro i heq
    by_cases ht' : e (d i) = i
    · exact Or.inl (show A i by simpa only [ht'] using heq)
    exact Or.inr ht'
  refine ⟨g,D,hg,hg',hs.ultra.pushforward d,fun m => ?_,?_,?_⟩
  · apply V.eventually_mono (hs.diverges h hk hp (g m+1))
    exact fun i hx => hg.lt_iff_lt.mp (show g m < g (d i) from hx)
  · apply V.eventually_mono (V.eventually_and he' hv)
    rintro i ⟨e',h',_⟩
    rw [e']
    exact h'
  rw [eq]
  exact hs

end InfinitaryCombinatorics.PCF
