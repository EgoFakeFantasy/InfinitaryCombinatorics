import InfinitaryCombinatorics.PCF.TailWitnesses

/-!
# Compressing a list of local tail labels

The width reduction uses only short lists of actual local cofinalities.
For each such label, pick one support witnessing it. A cover of the
union of those supports reflects through the same smooth system to all
the listed generators. In particular, the proof does not need a small
cofinal family of <σ subsets of θ.

This is a spectrum form of the short-jump argument of Shelah, Sh:E12,
Note 6.12. Both sides retain the same completeness parameter.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {μ σ θ κ τ : Cardinal.{u}} {a : I → Cardinal.{u}}

/-- On each fixed support of size at most θ, only <σ generators are
needed once the possible tail labels on small supports are listed. -/
theorem generator_cover_of_local_labels (hm : μ.IsSingular) (hs : σ.IsRegular)
    (hσ : σ ≤ μ.ord.cof) (hθ : μ.ord.cof ≤ θ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {B : Cardinal.{u} → Set I} (hB : ∀ ν, Generates a ν (B ν))
    {l : Point θ → Cardinal.{u}}
    (hl : ∀ S : Set I, #S ≤ θ → ∀ ν, TailWitness a S μ σ ν → ν ∈ range l)
    {S : Set I} (hS : #S ≤ θ) :
    ∃ ξ < μ, ∃ F : Set (Point θ), #F < σ ∧
      ∀ i ∈ S, ξ < a i → ∃ x ∈ F, i ∈ B (l x) := by
  classical
  obtain ⟨R,c,hR,hf,_⟩ := singular_factors hm
  obtain ⟨e⟩ := (show Nonempty (R ↪ Point θ) from
    hR.trans_le (hθ.trans_eq (mk_ord_toType _).symm))
  haveI : Nonempty R := ⟨(hf.tend _ hm.pos).choose⟩
  let d := c ∘ Function.invFun e
  let p (x : Point θ) (i : I) := i ∈ B (l x) ∨ a i ≤ d x
  let K := coveredIdeal hs p
  have htail (ξ) (hξ : ξ < μ) : K.Eventually fun i => ξ < a i := by
    obtain ⟨r,hr'⟩ := hf.tend _ hξ
    apply K.subset_small (covered_single hs p (e r))
    intro i hi
    right
    simpa only [d,Function.comp_apply,Function.leftInverse_invFun e.injective r] using
      (le_of_not_gt hi).trans (hr' r le_rfl).le
  have hind : K.Small (· ∈ S) := by
    by_contra hn
    obtain ⟨ν,hν,hpos⟩ := tailWitness_of_positive hr hp (covered_complete hs p) htail hn
    obtain ⟨x,rfl⟩ := hl S hS _ hν
    exact hpos _ (hB _) (K.subset_small (covered_single hs p x) (fun _ hi => Or.inl hi))
  obtain ⟨F,hF,hcov⟩ := hind
  let b : F → Cardinal.{u} := fun y => d y.val
  have hb (y : F) : b y < μ := hf.below _
  refine ⟨⨆ y, b y,iSup_lt_of_lt_cof_ord (hF.trans_le hσ) hb,F,hF,fun i his hi => ?_⟩
  obtain ⟨x,hx,hx'⟩ := hcov i his
  refine ⟨x,hx,hx'.resolve_right (fun h => hi.not_ge (h.trans ?_))⟩
  exact le_ciSup (show BddAbove (range b) from
    ⟨μ,by rintro _ ⟨y,rfl⟩; exact (hb y).le⟩) (⟨x,hx⟩ : F)


/-- Choose one small witness for each actual label. A small cover
of their combined support then works above a cutoff on the whole
domain, using the same generator system for both tests. -/
theorem generator_tail_of_representatives (hm : μ.IsSingular) (hs : σ.IsRegular)
    (hσ : σ ≤ μ.ord.cof) (hθ : μ.ord.cof ≤ θ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {B : Cardinal.{u} → Set I} (hB : JechSystem a B)
    {l : Point θ → Cardinal.{u}} (htest : TestsLabels a B l)
    (hl : ∀ S : Set I, #S ≤ θ → ∀ ν, TailWitness a S μ σ ν → ν ∈ range l)
    (hw : ∀ x, ∃ S : Set I, #S ≤ θ ∧ TailWitness a S μ σ (l x)) :
    ∃ ζ < μ, ∃ F : Set (Point θ), #F < σ ∧
      ∀ i, ζ < a i → ∃ x ∈ F, i ∈ B (l x) := by
  choose S hsx hwx using hw
  have hU : #(⋃ x, S x) ≤ θ :=
    union_size ((hs.aleph0_le.trans hσ).trans hθ) (mk_ord_toType _).le hsx
  obtain ⟨ξ,hξ,F,hF,hcov⟩ :=
    generator_cover_of_local_labels hm hs hσ hθ hr hp hB.generates hl hU
  let T := ⋃ x : F, B (l x.val)
  have hout : OuterUnion B σ T := ⟨F,fun x => l x.val,hF,rfl⟩
  have hcontain (x) : B (l x) ⊆ T := by
    apply htest.contains hr hout x
    apply (hwx x).completeOn hξ
    intro i hi h
    obtain ⟨y,hy,hey⟩ := hcov i ((subset_iUnion S x) hi) h
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hey⟩
  have hbounded : ∃ ζ < μ, ∀ i, ζ < a i → i ∈ T := by
    by_contra hn
    have hu (ζ) (hζ : ζ < μ) : ∃ i ∈ Tᶜ, ζ < a i := by
      by_contra he
      exact hn ⟨ζ,hζ,fun i hi => by
        by_contra ht
        exact he ⟨i,ht,hi⟩⟩
    obtain ⟨W,hw',hW,ν,hν⟩ := tailWitness_of_cofinal hm hr hp hσ hu
    obtain ⟨x,rfl⟩ := hl W (hW.trans hθ) ν hν
    obtain ⟨hv,K,hj,_,hev,_,htcf⟩ := hν
    have hb := (hB.generates _).eventually_of_tcf hr hp hv htcf
    exact hj.not_eventually_of_forall_not
      (fun i hi => hw' hi.1 (hcontain x hi.2)) (K.eventually_and hev hb)
  obtain ⟨ζ,hζ,hT⟩ := hbounded
  refine ⟨ζ,hζ,F,hF,fun i hi => ?_⟩
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hT i hi)
  exact ⟨y.val,y.property,hy⟩

/-- A short list of the small-width spectrum absorbs every larger
width, at the SAME completeness. No cardinal-arithmetic hypothesis
on the small subsets of θ enters. -/
theorem gamma_iff_of_short_spectrum (hm : μ.IsSingular) (hs : σ.IsRegular)
    (hσ : σ ≤ μ.ord.cof) (hθ : μ.ord.cof ≤ θ) (ht : θ < μ)
    (hw : θ < κ) {l : Point θ → Cardinal.{u}}
    (hl : ∀ ν, GammaRepresentable μ (Order.succ θ) σ ν → ν ∈ range l) :
    GammaRepresentable μ κ σ τ ↔ GammaRepresentable μ (Order.succ θ) σ τ := by
  classical
  refine ⟨fun h => ?_,fun h => h.mono (Order.succ_le_iff.mpr hw) le_rfl⟩
  by_contra hn
  have htau := h.2.1
  have hreg := h.2.2.1
  obtain ⟨_,_,_,I,a,J,hi,hin,hr,hp,hb,hj,hcomp,he,hJ,hmax⟩ := h
  rcases lt_or_ge θ #I with hbig|hle
  case inr =>
    exact hn ⟨hm,htau,hreg,I,a,J,Order.lt_succ_iff.mpr hle,hin,hr,hp,hb,hj,hcomp,he,hJ,hmax⟩
  let P (ν) := ∃ S : Set I, #S ≤ θ ∧ TailWitness a S μ σ ν
  have hcof (ξ) (hξ : ξ < μ) : ∃ i ∈ (univ : Set I), ξ < a i := by
    by_contra h
    exact hj.not_eventually_of_forall_not (fun i hi => h ⟨i,trivial,hi⟩) (he _ hξ)
  obtain ⟨S,_,hS,ν₀,h₀⟩ := tailWitness_of_cofinal hm hr hp hσ hcof
  let k (x) := if P (l x) then l x else ν₀
  have hw' (x) : P (k x) := by
    unfold k
    split
    · assumption
    · exact ⟨S,hS.trans hθ,h₀⟩
  have hrep (ν) (h : P ν) : GammaRepresentable μ (Order.succ θ) σ ν := by
    obtain ⟨W,hW,hν⟩ := h
    exact hν.representable hm ht hr hb hW
  have hlabel (W : Set I) (hW : #W ≤ θ) (ν) (hν : TailWitness a W μ σ ν) :
      ν ∈ range k := by
    have h : P ν := ⟨W,hW,hν⟩
    obtain ⟨x,rfl⟩ := hl ν (hrep ν h)
    exact ⟨x,if_pos h⟩
  have hlow (x) : k x < τ :=
    lt_of_not_ge fun h => hn ((hrep _ (hw' x)).no_holes hreg htau h)
  have hposs (x) : Possible a (k x) := by
    obtain ⟨W,_,hW⟩ := hw' x
    exact (hW.completeOn (T := W) hm.pos (fun _ hi _ => hi)).completePossible.possible hr
  obtain ⟨B,hB,htest⟩ := jech_tests_small hr hp
    (fun i => (mk_ord_toType θ).trans_lt (hbig.trans (hp i))) hposs
  obtain ⟨ξ,hξ,F,hF,hcover⟩ :=
    generator_tail_of_representatives hm hs hσ hθ hr hp hB htest hlabel hw'
  have hle := below_le_of_directed (directed_of_tcf hr hreg hJ le_rfl)
  have hsmall (x : F) : J.Small (· ∈ B (k x.val)) :=
    hle _ (below_mono a (Order.succ_le_iff.mpr (hlow x.val)) _ (hB.generates _).small)
  apply hj
  apply J.subset_small (J.union_small (hcomp hF (fun x : F => B (k x.val)) hsmall) (he ξ hξ))
  intro i _
  by_cases hi : ξ < a i
  · obtain ⟨x,hx,hix⟩ := hcover i hi
    exact Or.inl (mem_iUnion.mpr ⟨⟨x,hx⟩,hix⟩)
  exact Or.inr hi

end InfinitaryCombinatorics.PCF
