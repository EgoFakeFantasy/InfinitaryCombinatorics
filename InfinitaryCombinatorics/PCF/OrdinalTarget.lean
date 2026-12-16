import InfinitaryCombinatorics.PCF.SectionTail

/-!
# Lifting true cofinality to a specified ordinal endpoint
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I : Type u} {J : Ideal I} {A : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {F : Section A} {g : I → Ordinal.{u}}

/-- For each coordinate take a genuine cofinal map, then run those
maps along one true product scale. -/
theorem target_sequence (hj : J.IsProper) (hr : ∀ i, (g i).cof.IsRegular)
    (hc : HasTrueCofinality (frame (fun i => (g i).cof) J) (length τ)) :
    ∃ s : Point τ → I → Ordinal.{u}, OrdinalProduct.Increasing J s ∧
      ExactUpper J s g ∧ ∀ y i, s y i < g i := by
  classical
  let b (i) := (g i).cof
  obtain ⟨p,hp⟩ := row_scale_exists hr hj hc
  choose e hem hec using fun i =>
    fundamental (κ := b i) (T := (g i).ToType) (Ordinal.cof_toType _).symm
  let q (i) (x : Point (b i)) := (Ordinal.ToType.mk.symm (e i x)).val
  have hq (i) : StrictMono (q i) :=
    fun _ _ hxy => Ordinal.ToType.mk.symm.strictMono (hem i hxy)
  let s (y : Point τ) (i) := q i (p y i)
  have hs (y i) : s y i < g i := (Ordinal.ToType.mk.symm (e i (p y i))).property
  refine ⟨s,fun _ _ h => J.eventually_mono (hp.inc h) fun i h' => hq i h',
    ⟨fun y => J.eventually_of_forall (hs y),?_⟩,hs⟩
  intro d hd
  have liftAt (i) : ∃ t : Point (b i), d i < g i → d i ≤ q i t := by
    by_cases hl : d i < g i
    · obtain ⟨_,⟨t,rfl⟩,ht⟩ := hec i (Ordinal.ToType.mk ⟨d i,hl⟩)
      have hle := Ordinal.ToType.mk.symm.monotone ht
      rw [OrderIso.symm_apply_apply] at hle
      exact ⟨t,fun _ => hle⟩
    exact ⟨Classical.choice (point_nonempty (hr i)),fun h => (hl h).elim⟩
  choose f hf using liftAt
  obtain ⟨y,hy⟩ := hp.cofinal f
  exact ⟨y,J.eventually_mono (J.eventually_and hd hy) fun i h =>
    (hf i h.1).trans_lt (hq i h.2)⟩

end InfinitaryCombinatorics.PCF
