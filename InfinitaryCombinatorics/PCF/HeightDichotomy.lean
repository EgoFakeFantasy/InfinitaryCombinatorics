import InfinitaryCombinatorics.PCF.HeightCone

/-!
# Either a full cone on U, or a long increasing family on U

The height threshold depends on the site. The first branch works
for every admissible graph above it. In the second branch a lower
label can never be repeated cofinally, even for very sparse sets of
allowed heights.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ θ τ : Cardinal.{u}} {U : Ideal I} {P : (I → ℕ) → Prop}
  {r : I → ℕ → A} {T : Set A}

theorem height_dichotomy (ht : HeightCofinality U θ)
    (hu : U.IsUltrafilterDual) (hk : ℵ₀ ≤ κ) (hT : #T ≤ κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i) (ha : ∀ i, #A < a i)
    (hB : JechSystem a B)
    (hbig : HeightCone U P (fun g => (heightLaw U r g).Eventually (T ∩ B τ : Set A)))
    (hlo : ∀ ν < τ, HeightCone U P (fun g => (heightLaw U r g).Small (B ν))) :
    HeightCone U P (fun g => HasTrueCofinality (frame a (heightLaw U r g)) (length τ)) ∨
    ∃ f b, RisingSpectrum a r U P κ θ τ f b := by
  classical
  refine or_iff_not_imp_left.mpr fun hn => ?_
  let R (g : I → ℕ) (ν : Cardinal.{u}) :=
    P g ∧ (heightLaw U r g).Eventually (T ∩ B τ : Set A) ∧ ν < τ ∧ ν.IsRegular ∧
      HasTrueCofinality (frame a (heightLaw U r g)) (length ν)
  have hv (g) : (heightLaw U r g).IsUltrafilterDual := hu.pushforward _
  obtain ⟨d,hd⟩ := hbig
  have hco (H : I → ℕ) : ∃ g ν, R g ν ∧ U.Eventually fun i => H i < g i := by
    by_contra h
    apply hn
    refine ⟨fun i => max (d i) (H i),fun g hg he => ?_⟩
    have hmem := hd g hg (U.eventually_mono he fun _ p => (le_max_left _ _).trans_lt p)
    obtain ⟨ν,hν,hc⟩ := ultra_tcf_indexed hr (hv g)
    have hle := hB.tcf_le_of_mem (hv g) hc
      ((heightLaw U r g).eventually_mono hmem (Q := B τ) fun _ t => t.2)
    rcases hle.eq_or_lt with rfl | hlt
    · exact hc
    exact (h ⟨g,ν,⟨hg,hmem,hlt,hν,hc⟩,U.eventually_mono he fun _ p =>
      (le_max_right _ _).trans_lt p⟩).elim
  have hskip (ν) : ∃ t : I → ℕ, ∀ g, R g ν → ¬ U.Eventually fun i => t i < g i := by
    by_cases h : ν < τ
    · obtain ⟨t,ht'⟩ := hlo ν h
      exact ⟨t,fun g hg hgt => ultra_generator hr ha (hB.generates ν) (hv g) hg.2.2.2.2
        (ht' g hg.1 hgt)⟩
    exact ⟨fun _ => 0,fun _ hg => (h hg.2.2.1).elim⟩
  obtain ⟨f,b,hf,hb,hs⟩ := ht.rising hu hco hskip
  have hgraph (x) := (hs x).2.2.2.2
  have wide (x) : κ < b x := by
    have h : Possible a (b x) := ⟨(hs x).2.2.2.1,_,hv _,hgraph x⟩
    obtain ⟨i,hi⟩ := h.lower hr
    exact (hp i).trans_le hi
  exact ⟨f,b,hf,fun x => (hs x).1,hb,fun x => (hs x).2.2.1,fun x => (hs x).2.2.2.1,
    wide,hgraph,hf.captures ht.regular hu hk hT hr hp ha hB (fun x => (hs x).1)
      (fun x => (hs x).2.1) hlo hgraph⟩

end InfinitaryCombinatorics.PCF
