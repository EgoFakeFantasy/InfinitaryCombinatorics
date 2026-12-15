import InfinitaryCombinatorics.PCF.SlalomCoupling

/-!
# Two products over the same ultrafilter on sites and heights

A scale on the horizontal trace transfers simultaneously to the
original positive rows and to the compressed rows. In particular,
even if the replacements are strictly larger, the two true
cofinalities still coincide for this very coupling.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}
  {D : Ideal ℕ} {W : Ideal (I × ℕ)}

/-- Coordinate pullback after applying a horizontal slalom. The
progressiveness requirement here concerns the possibly repeated
coordinates on the actual domain of the coupling. -/
theorem SlalomCoupling.tcf (h : SlalomCoupling U D W)
    {X : Type u} {a : X → Cardinal.{u}} {r : I → ℕ → X}
    (hr : ∀ x, (a x).IsRegular) (hp : ∀ x, #(I × ℕ) < a x)
    (ht : τ.IsRegular)
    (hs : HasTrueCofinality (frame a (rowTailIdeal U r (fun _ => univ))) (length τ)) :
    HasTrueCofinality (frame (fun z => a (r z.1 z.2)) W) (length τ) := by
  let f : I × ℕ → X := fun z => r z.1 z.2
  let J := rowTailIdeal U r (fun _ => univ)
  have hle : J.Le (W.pushforward f) := by
    intro A ha
    have he : J.Eventually (fun x => ¬ A x) := J.subset_small ha fun _ hx => not_not.mp hx
    have hw : W.Eventually (fun z => ¬ A (f z)) := by
      apply h.slalom (P := fun i n => ¬ A (r i n))
      apply U.eventually_mono (rowTailIdeal_eventually.mp he)
      rintro i ⟨m,hm⟩
      exact ⟨m,fun n hn => hm n hn (mem_univ _)⟩
    exact W.subset_small hw (fun _ hx hh => hh hx)
  obtain ⟨s⟩ := strict_scale_of_tcf hr hs ht
  have hf := tcf_of_scale _ ht ((s.withLargerIdeal _ hle).toScale (h.ultra.1.pushforward f))
  obtain ⟨ν,hν,hc⟩ := ultra_tcf_indexed (fun z => hr (f z)) h.ultra
  have hm := tcf_pushforward_of_small_fibres f (fun _ => rfl) hr
    (fun x => (mk_set_le {z | f z = x}).trans_lt (hp x)) h.ultra.1 hν hc
  have he : ν = τ := unique_tcf _ hm hf
  exact he ▸ hc

/-- Both sequences are read at the same pair of indices in the
original universe. No quotient of one by the other is required. -/
theorem FinitePacketMap.coupled_tcf (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hj : SlalomCoupling U D W) :
    HasTrueCofinality (frame (fun z => finStep (k z.1) (z.2+1)) W) (length τ) ∧
      HasTrueCofinality (frame (fun z => finStep (k (p z.1 z.2)) (z.2+1)) W) (length τ) := by
  have ha := rowArray_regular hk
  have hpr := rowArray_progressive hk hp
  let H : I → Set ℕ := fun _ => univ
  have hh : U.Eventually (fun i => IsCofinal (H i)) :=
    U.eventually_of_forall fun _ n => ⟨n,mem_univ _,le_rfl⟩
  obtain ⟨_,_,ht',hs⟩ := h.tcf hk hp hw hB hu hc ht hh
  refine ⟨?_,hj.tcf ha hpr ht' hs⟩
  let r (i : I) (n : ℕ) := (i,n+1)
  have he : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m,
      r i n ∈ B τ ∧ (i,n+1) ∈ B (rowArray k (r i n)) := by
    apply U.eventually_mono (h.eventually hk hp hB hu hc ht)
    rintro i ⟨m,hm⟩
    refine ⟨m,fun n hn => ?_⟩
    obtain ⟨_,h1,h2⟩ := hm n hn
    exact ⟨hB.transitive _ _ h1 h2,(hB.generates _).fiber ha hpr rfl⟩
  have ho := rowTail_tcf hk hp hw hB hu ht he hh
  exact hj.tcf ha hpr ho.1 ho.2

end InfinitaryCombinatorics.PCF
