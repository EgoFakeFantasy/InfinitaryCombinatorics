import InfinitaryCombinatorics.PCF.SpectralPairIdeal

/-!
# Strict comparison in the dual obstruction

For a fixed pair ultrafilter the original coordinate is strictly
below the selected label, which is strictly below the true
cofinality on the first projection. Every rectangle carrying a
sufficiently short list of inner labels is negligible.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I : Type u} {X : Type v} {a : I → Cardinal.{u}}
    {b : X → Cardinal.{u}} {Z : Ideal (I × X)} {τ : Cardinal.{u}}

theorem spectralPairIdeal.strict (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hb : ∀ x, Possible a (b x))
    (hz : Z.IsUltrafilterDual) (he : Ideal.Le (spectralPairIdeal a b) Z)
    (ht : HasTrueCofinality (frame a (Z.pushforward Prod.fst)) (length τ)) :
    Z.Eventually fun z => a z.1 < b z.2 ∧ b z.2 < τ := by
  have h₁ : (spectralPairIdeal a b).Small (fun z => b z.2 < a z.1) := by
    apply spectralPairIdeal.vertical (R := {z : I × X | b z.2 < a z.1})
    intro x hx
    obtain ⟨i,hi⟩ := ((possible_restrict_iff hr _).mpr hx).lower (fun i => hr i.val)
    exact (show b x < a i.val from i.property).not_ge hi
  have h₂ : SpectralExpansionBound a b (fun x => {i | a i = b x}) := by
    intro ν hn
    obtain ⟨T,hT⟩ := progressive_generator hr hp hn
    refine ⟨T,hT,(belowIdeal a _).subset_small ((small_closure hr hp).mpr hT.small) ?_⟩
    rintro i ⟨x,hx,hi⟩
    change OnSupport a T (a i)
    exact (show a i = b x from hi).symm ▸ hx
  have hu := hz.pushforward (Prod.fst : I × X → I)
  obtain ⟨ν,hν,h'⟩ := ultra_tcf_indexed hr hu
  obtain rfl := unique_tcf _ ht h'
  obtain ⟨T,hT⟩ := progressive_generator hr hp (show Possible a τ from ⟨hν,_,hu,ht⟩)
  have h₃ : SpectralExpansionBound a b (fun x => {i | i ∈ T ∧ τ ≤ b x}) := by
    intro θ hh
    obtain ⟨S,hS⟩ := progressive_generator hr hp hh
    refine ⟨S,hS,?_⟩
    by_cases h : τ ≤ θ
    · exact (belowIdeal a _).subset_small
        (below_mono a (Order.succ_le_succ h) _ hT.small)
        (fun _ hi => by obtain ⟨_,_,hl,_⟩ := hi; exact hl)
    apply (belowIdeal a _).subset_small (belowIdeal a _).empty_small
    rintro i ⟨x,hx,_,hle⟩
    exact h (hle.trans (Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp hS.small _ hx)))
  have hs := (hu.small_or_compl_small (· ∈ T)).resolve_left (ultra_generator hr hp hT hu ht)
  apply Z.subset_small (Z.union_small (Z.union_small (he _ h₁)
    (he _ (h₂.transfer hr hp hb).pairs_small)) (Z.union_small
    (he _ (h₃.transfer hr hp hb).pairs_small) hs))
  intro z h
  by_cases l : a z.1 < b z.2
  · refine Or.inr (or_iff_not_imp_right.mpr fun hz' => ⟨not_not.mp hz',?_⟩)
    exact le_of_not_gt fun h' => h ⟨l,h'⟩
  exact Or.inl (lt_or_eq_of_le (le_of_not_gt l) |>.imp_right Eq.symm)

/-- A simultaneous restriction of both projections. The size bound
applies only to labels really supported on the rectangle. -/
theorem spectralPairIdeal.rectangle (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hb : ∀ x, Possible a (b x)) {S : Set I} {D : Set X}
    {δ : Cardinal.{u}} (hs : (range (fun i : S => a i.val) ∩ Iic δ).Finite)
    (hD : #{ν | ν ∈ b '' D ∧ OnSupport a S ν} ≤ lift.{u+1} δ) :
    (spectralPairIdeal a b).Small (fun z => z.1 ∈ S ∧ z.2 ∈ D) := by
  let c (i : S) := a i.val
  have p (i : S) : #S < c i := (mk_set_le S).trans_lt (hp i.val)
  let Λ := {ν | ν ∈ b '' D ∧ OnSupport a S ν}
  obtain ⟨C,hc,test⟩ := jech_tests_set (a := c) (Λ := Λ) (fun i => hr i.val) p hD hs
    (fun _ h => (possible_restrict_iff hr S).mpr h.2)
  let B (x : X) := {i | x ∈ D ∧ i ∈ (Subtype.val : S → I) '' C (b x)}
  have ht : SpectralExpansionBound c (fun y : Λ => y.val) (fun y => C y.val) := by
    intro ν _
    refine ⟨_,hc.generates ν,(belowIdeal c _).subset_small (hc.generates ν).small ?_⟩
    rintro i ⟨x,hx,hi⟩
    exact test ν x hx hi
  have hb' : SpectralExpansionBound a b B := by
    intro ν hn
    obtain ⟨T,hT⟩ := progressive_generator hr hp hn
    have hq := ht.transfer (fun i => hr i.val) p
      (fun x => (possible_restrict_iff hr S).mpr x.property.2)
    have sm := hq.cross_small (fun i => hr i.val) hr (fun i => (mk_set_le S).trans_lt (hp i)) hT.small
    have sm' := (below_image_iff (Subtype.val : S → I) hr p _).mpr sm
    refine ⟨T,hT,(belowIdeal a _).subset_small sm' ?_⟩
    rintro i ⟨x,hx,hD',j,hj,rfl⟩
    have hc' : Possible c (b x) := by_contra fun h => by
      rw [hc.empty _ h] at hj
      exact hj.elim
    exact ⟨j,⟨⟨b x,⟨x,hD',rfl⟩,(possible_restrict_iff hr S).mp hc'⟩,hx,hj⟩,rfl⟩
  refine ⟨B,hb'.transfer hr hp hb,?_⟩
  intro x ho
  have span : OnSupport a ((Subtype.val : S → I) '' (C (b x))ᶜ) (b x) := by
    apply ho.mono
    rintro i ⟨⟨hi,hx⟩,he⟩
    exact ⟨⟨i,hi⟩,fun h => he ⟨hx,⟨⟨i,hi⟩,h,rfl⟩⟩,rfl⟩
  exact (hc.generates _).not_on_compl (fun i => hr i.val) p
    ((onSupport_image_local (Subtype.val : S → I) hr _
      (fun i _ => (mk_set_le _).trans_lt (p i))).mp span)

end InfinitaryCombinatorics.PCF
