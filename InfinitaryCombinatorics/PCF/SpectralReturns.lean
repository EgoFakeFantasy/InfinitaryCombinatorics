import InfinitaryCombinatorics.PCF.SpectralPairCuts

/-!
# Localized spectral returns

On every positive restriction of the pair filter the corresponding
labels already generate its original cofinality on a small set. This
is a statement about a prescribed cofinality, not just a lower bound
on the size of the restricted spectrum.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {Z : Ideal (I × X)} {τ : Cardinal.{u}} {D : Set X}

theorem SmallOn.pullback {S : Set I} (h : SmallOn b #I D τ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ x, Possible a (b x)) (hs : ∀ x ∈ D, OnSupport a S (b x)) :
    OnSupport a S τ := by
  obtain ⟨T,hT,ht,hh⟩ := h
  apply (possible_restrict_iff hr S).mp
  exact possible_of_possible (fun i : S => hr i.val) (fun i => ht.trans_lt (hp i.val))
    (fun x : T => (possible_restrict_iff hr S).mpr (hs _ (hT x.property)))
    ((possible_restrict_iff (fun x => (hb x).1) T).mpr hh)

/-- Even without progressivity on X, every positive label family has
a subfamily of size at most the original domain witnessing exactly τ. -/
theorem spectralPairIdeal.returns (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hb : ∀ x, Possible a (b x))
    (hz : Z.IsUltrafilterDual) (he : Ideal.Le (spectralPairIdeal a b) Z)
    (ht : HasTrueCofinality (frame a (Z.pushforward Prod.fst)) (length τ))
    (hi : ℵ₀ ≤ #I) (hd : ¬ (Z.pushforward Prod.snd).Small (· ∈ D)) :
    SmallOn b #I D τ := by
  let U := Z.pushforward (Prod.fst : I × X → I)
  let V := Z.pushforward (Prod.snd : I × X → X)
  have hu := hz.pushforward (Prod.fst : I × X → I)
  have hv := hz.pushforward (Prod.snd : I × X → X)
  obtain ⟨ν,hν,ht'⟩ := ultra_tcf_indexed hr hu
  obtain rfl := unique_tcf _ ht ht'
  obtain ⟨S,hS⟩ := progressive_generator hr hp (show Possible a τ from ⟨hν,_,hu,ht⟩)
  let A := {ρ | ∃ T ⊆ D, V.Eventually (· ∈ T) ∧ IsGreatest {ξ | SmallOn b #I T ξ} ρ}
  have get (T : Set X) (h : V.Eventually (· ∈ T)) : ∃ ρ, IsGreatest {ξ | SmallOn b #I T ξ} ρ :=
    smallOn_maximum hi le_rfl hr hp hb (by_contra fun e => hv.isProper
      (V.subset_small h fun x _ h' => e ⟨x,h'⟩))
  have hD : V.Eventually (· ∈ D) := (hv.small_or_compl_small _).resolve_left hd
  obtain ⟨ρ0,h₀⟩ := get D hD
  obtain ⟨ρ,⟨T,hT,hvT,hρ⟩,hmin⟩ :=
    Cardinal.lt_wf.has_min A ⟨ρ0,D,Subset.rfl,hD,h₀⟩
  have eq (W : Set I) (hw : ¬ U.Small (· ∈ W)) : OnSupport a W ρ := by
    let E := {x | x ∈ T ∧ OnSupport a W (b x)}
    have hev : V.Eventually (· ∈ E) :=
      V.eventually_and hvT (spectralPairIdeal.shadow hz he hw)
    obtain ⟨ξ,hξ⟩ := get E hev
    have et : E ⊆ T := fun _ h => h.1
    have hi' : ξ ≤ ρ := hρ.2 ((show SmallOn b #I E ξ from hξ.1).mono et)
    obtain rfl := hi'.eq_or_lt.resolve_right (hmin ξ ⟨E,et.trans hT,hev,hξ⟩)
    exact SmallOn.pullback hξ.1 hr hp hb (fun _ h => h.2)
  have low := Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp hS.small ρ
    (eq S (ultra_generator hr hp hS hu ht)))
  rcases low.eq_or_lt with h | h
  · exact h ▸ (show SmallOn b #I T ρ from hρ.1).mono hT
  obtain ⟨B,hB⟩ := progressive_generator hr hp (SmallOn.possible hρ.1 hr hp hb)
  have small : U.Small (· ∈ B) := positive_threshold a hu ht (Order.succ_le_of_lt h) (· ∈ B) hB.small
  exact (hB.not_on_compl hr hp (eq Bᶜ (fun hn => hu.not_small_and_compl_small (· ∈ B)
    ⟨small,hn⟩))).elim

end InfinitaryCombinatorics.PCF
