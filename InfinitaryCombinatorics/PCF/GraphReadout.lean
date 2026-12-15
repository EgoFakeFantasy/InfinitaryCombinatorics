import InfinitaryCombinatorics.PCF.GraphLawCompression
import InfinitaryCombinatorics.PCF.GammaStrict

/-!
# Reading a joint graph law on the original index sets

A readout may identify sites. Both domains and every fibre have
size strictly smaller than all the regular coordinates. In particular
a constant observable is allowed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I J A : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {T : Set I} {W : Ideal (I × ℕ)} {R : Set (I × ℕ)}
  {Z : J → Set (I × ℕ)}
  {P : (I → ℕ) → Prop}

theorem readout_tcf_iff {U : Ideal I} (r : I → A)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hu : U.IsUltrafilterDual) (ν : Cardinal.{u}) :
    HasTrueCofinality (frame a (U.pushforward r)) (length ν) ↔
      HasTrueCofinality (frame (a ∘ r) U) (length ν) := by
  obtain ⟨τ,hτ,ht⟩ := ultra_tcf_indexed (fun i => hr (r i)) hu
  have he := tcf_pushforward_of_small_fibres r (fun _ => rfl) hr
    (fun i => (mk_set_le _).trans_lt (hp i)) hu.1 hτ ht
  exact ⟨fun h => unique_tcf _ he h ▸ ht,fun h => unique_tcf _ ht h ▸ he⟩

/-- Every readout is preserved as an actual equality of true
cofinalities, without requiring the target below a bound. -/
theorem graph_readouts (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #A < a i)
    (hB : JechSystem a B) (hk : ℵ₀ ≤ #T) (hi : ∀ i, #I < a i)
    (hw : W.IsUltrafilterDual) (he : W.Eventually fun z => z.1 ∈ T)
    (hm : ∀ S : Set I, (W.pushforward Prod.fst).Eventually S → #T ≤ #S)
    (hR : W.Eventually R) (hj : #J ≤ #T) (hz : ∀ j, W.Eventually (Z j))
    (d : J → I × ℕ → A)
    (hf : ∀ (X : Type u) [Nonempty X] (Q : X → Set I) (w : X → I → ℕ),
      #X ≤ #T → (∀ x, #T ≤ #(Q x)) → (∀ x, ∀ i ∈ Q x, (i,w x i) ∈ R) →
      ∃ g, P g ∧ ∀ x, #T ≤ #{i ∈ Q x | g i = w x i}) :
    ∃ (g : I → ℕ) (U : Ideal I), P g ∧ U.IsUltrafilterDual ∧
      U.Eventually (fun i => (i,g i) ∈ R) ∧
      (∀ S : Set I, U.Eventually S → #T ≤ #S) ∧
      (∀ j, U.Eventually fun i => (i,g i) ∈ Z j) ∧
      ∀ j (ν : Cardinal.{u}), HasTrueCofinality (frame (a ∘ d j) W) (length ν) ↔
        HasTrueCofinality (frame (fun i => a (d j (i,g i))) U) (length ν) := by
  choose τ _ hc using fun j => ultra_tcf_indexed hr (hw.pushforward (d j))
  have hI : ℵ₀ ≤ #I := hk.trans (mk_set_le _)
  have hi' (i) : #(I × ℕ) < a i := by
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0]
    exact (mul_le_mul' le_rfl hI).trans_lt ((mul_eq_self hI).trans_lt (hi i))
  obtain ⟨g,U,hg,hu,hs,hk',hz',ht⟩ :=
    graph_law_of_refinement hr hp hB hk (fun i => (mk_set_le _).trans_lt (hi i))
      hw he hm hR hj hz hc hf
  refine ⟨g,U,hg,hu,hs,hk',hz',fun j ν => ?_⟩
  have hW := (readout_tcf_iff (d j) hr hi' hw _).mp (hc j)
  have hU := (readout_tcf_iff (fun i => d j (i,g i)) hr hi hu _).mp (ht j)
  exact ⟨fun h => unique_tcf _ hW h ▸ hU,fun h => unique_tcf _ hU h ▸ hW⟩

end InfinitaryCombinatorics.PCF
