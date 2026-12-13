import InfinitaryCombinatorics.PCF.GammaStrict

/-!
# Closure and continuity for Γ-representability

Eisworth, *The Pseudopower Dichotomy*, (1.4.10) and Proposition 1.4.4.
The common argument uses a dependent sum of products with complete
ideals. The reduction to distinct coordinates is done only after taking
the sum, so that the representations need not use disjoint supports.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I B : Type u} {T : I → Type u} {a : I → Cardinal.{u}}
  {J : Ideal I} {μ θ σ τ : Cardinal.{u}}

theorem complete_pushforward (hc : SetIdeal.CompleteBelow J σ) (p : I → B) :
    SetIdeal.CompleteBelow (J.pushforward p) σ := by
  intro X hx f hf
  exact J.subset_small (hc hx (fun x => p ⁻¹' f x) hf) fun i hi => by
    obtain ⟨x,hx⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨x,hx⟩

/-- The ideal on the disjoint union of the inner domains, with outer
quantification over J and inner quantification over the corresponding
ideal. Reuses the common-domain Fubini operation. -/
def sumIdeal (J : Ideal I) (D : ∀ i, Ideal (T i)) : Ideal (Σ i, T i) :=
  J.fubini fun i => (D i).pushforward (Sigma.mk i)

theorem sumIdeal_proper (hj : J.IsProper) {D : ∀ i, Ideal (T i)}
    (hd : ∀ i, (D i).IsProper) : (sumIdeal J D).IsProper :=
  fun h => hj.not_eventually_of_forall_not (fun i => hd i) h

theorem sumIdeal_complete (hc : SetIdeal.CompleteBelow J σ) {D : ∀ i, Ideal (T i)}
    (hd : ∀ i, SetIdeal.CompleteBelow (D i) σ) :
    SetIdeal.CompleteBelow (sumIdeal J D) σ := by
  intro X hx f hf
  let A (x : X) := {i | ¬ (D i).Small fun j => (⟨i,j⟩ : Σ i, T i) ∈ f x}
  apply J.subset_small (hc hx A hf)
  intro i hi
  by_contra hn
  apply hi
  apply (D i).subset_small
    (hd i hx (fun x => (Sigma.mk i) ⁻¹' f x)
      (fun x => Classical.byContradiction fun h => hn (mem_iUnion.mpr ⟨x,h⟩)))
  intro j h
  obtain ⟨x,hx⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨x,hx⟩

/-- The true cofinality of the iterated product is realized in the
single sum product, for arbitrary proper ideals, not just ultrafilters. -/
theorem tcf_sumIdeal {D : ∀ i, Ideal (T i)} {b : ∀ i, T i → Cardinal.{u}}
    (hj : J.IsProper) (hd : ∀ i, (D i).IsProper) (hr : ∀ i, (a i).IsRegular)
    (hb : ∀ i j, (b i j).IsRegular) (ht : τ.IsRegular)
    (inner : ∀ i, HasTrueCofinality (frame (b i) (D i)) (length (a i)))
    (outer : HasTrueCofinality (frame a J) (length τ)) :
    HasTrueCofinality (frame (fun t : Σ i, T i => b t.1 t.2) (sumIdeal J D)) (length τ) := by
  choose s hs hco using fun i => (tcf_iff_strict_sequence (hb i) (hd i) (hr i)).mp (inner i)
  obtain ⟨d,hinc,hend⟩ := (tcf_iff_strict_sequence hr hj ht).mp outer
  apply (tcf_iff_strict_sequence (fun t => hb t.1 t.2) (sumIdeal_proper hj hd) ht).mpr
  refine ⟨fun x t => s t.1 (d x t.1) t.2,?_,?_⟩
  · intro x y hxy
    exact J.eventually_mono (hinc hxy) fun i hi => hs i hi
  · intro g
    choose r h using fun i => hco i (fun j => g ⟨i,j⟩)
    obtain ⟨x,hx⟩ := hend r
    exact ⟨x,J.eventually_mono hx fun i hi =>
      (D i).eventually_mono ((D i).eventually_and (h i) (hs i hi)) fun _ h' => h'.1.trans h'.2⟩

/-- An indexed product witnessing Γ-representability may have repeated
labels. First discard the small coordinates and then identify equal
labels. Neither step changes the completeness requirement on J. -/
theorem GammaRepresentable.of_product (hm : μ.IsSingular) (hθ : θ ≤ μ) (hi : #I < θ)
    (hr : ∀ i, (a i).IsRegular) (hb : ∀ i, a i < μ)
    (hj : J.IsProper) (hc : SetIdeal.CompleteBelow J σ)
    (he : ∀ ρ < μ, J.Eventually fun i => ρ < a i)
    (ht : τ.IsRegular) (h : HasTrueCofinality (frame a J) (length τ)) :
    GammaRepresentable μ θ σ τ := by
  let S := {i | #I < a i}
  have hs : J.Eventually S := he _ (hi.trans_le hθ)
  let K := J.restrictAlong (Subtype.val : S → I)
  have hk : K.IsProper := by
    intro hn
    exact hj (J.subset_small (J.union_small hn hs) fun i _ =>
      or_iff_not_imp_right.mpr fun hi => ⟨⟨i,not_not.mp hi⟩,rfl,trivial⟩)
  obtain ⟨s⟩ := strict_scale_of_tcf hr h ht
  obtain ⟨t⟩ := strict_restrict hr s S
  let f (i : S) : Point μ := Ordinal.ToType.mk ⟨(a i.val).ord,ord_lt_ord.mpr (hb _)⟩
  let R := range f
  let p (i : S) : R := ⟨f i,mem_range_self _⟩
  let b (x : R) := (Ordinal.ToType.mk.symm x.val).val.card
  have eq (i : S) : a i.val = b (p i) := by simp [b,p,f]
  have hin : Function.Injective b := by
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩ hij
    have e := (eq i).trans (hij.trans (eq j).symm)
    exact Subtype.ext (Ordinal.ToType.mk.injective.eq_iff.mpr
      (Subtype.ext (congrArg Cardinal.ord e)))
  have hreg (j) : (b j).IsRegular := by
    obtain ⟨_,i,rfl⟩ := j
    exact (eq i) ▸ hr i.val
  have hlt (j) : b j < μ := by
    obtain ⟨_,i,rfl⟩ := j
    exact (eq i).symm.trans_lt (hb _)
  have hsmall (j) : #{i // p i = j} < b j := by
    obtain ⟨_,i,rfl⟩ := j
    exact (mk_subtype_le _).trans_lt ((mk_subtype_le _).trans_lt
      ((show #I < a i.val from i.property).trans_eq (eq i)))
  apply (gammaRepresentable_iff hm hθ).mpr
  refine ⟨#I,hi,ht,R,b,K.pushforward p,mk_range_le.trans (mk_subtype_le _),hin,hreg,hlt,
    hk.pushforward p,complete_pushforward (complete_restrict hc S) p,?_,
    tcf_pushforward_of_small_fibres p eq hreg hsmall hk ht (tcf_of_scale _ ht (t.toScale hk))⟩
  intro ρ hρ
  apply J.subset_small (he ρ hρ)
  rintro _ ⟨i,rfl,hi⟩ hlt
  exact hi (hlt.trans_eq (eq i))

/-- Composition at a limit of bases. The inner representations need not
share a domain, a size bound below θ, or an ideal. -/
theorem GammaRepresentable.compose {ν : I → Cardinal.{u}}
    (hm : μ.IsSingular) (hθ : θ ≤ μ) (hreg : θ.IsRegular) (hi : #I < θ)
    (hj : J.IsProper) (hc : SetIdeal.CompleteBelow J σ)
    (hv : ∀ i, ν i ≤ μ) (he : ∀ ρ < μ, J.Eventually fun i => ρ < ν i)
    (h : ∀ i, GammaRepresentable (ν i) θ σ (a i)) (ht : τ.IsRegular)
    (ho : HasTrueCofinality (frame a J) (length τ)) :
    GammaRepresentable μ θ σ τ := by
  choose T b D hs _hr hr _hp hb hd hk ha htcf _hm using fun i => (h i).2.2.2
  have size : #(Σ i, T i) < θ :=
    (mk_sigma T).trans_lt (sum_lt_of_isRegular hreg hi hs)
  refine GammaRepresentable.of_product (a := fun t : Σ i, T i => b t.1 t.2)
    hm hθ size (fun t => hr _ _) (fun t => (hb _ _).trans_le (hv _))
    (sumIdeal_proper hj hd) (sumIdeal_complete hc hk) ?_ ht
    (tcf_sumIdeal hj hd (fun i => (h i).2.2.1) hr ht htcf ho)
  intro ρ hρ
  exact J.eventually_mono (he ρ hρ) fun i hi => ha i ρ hi

/-- Closure of PPΓ under σ-complete pcf of sets of size below θ,
Eisworth (1.4.10). The indexing of the outer family may have repetitions. -/
theorem GammaRepresentable.closed (hm : μ.IsSingular) (hθ : θ ≤ μ) (hreg : θ.IsRegular)
    (hi : #I < θ) (hj : J.IsProper) (hc : SetIdeal.CompleteBelow J σ)
    (h : ∀ i, GammaRepresentable μ θ σ (a i)) (ht : τ.IsRegular)
    (ho : HasTrueCofinality (frame a J) (length τ)) :
    GammaRepresentable μ θ σ τ :=
  GammaRepresentable.compose (ν := fun _ => μ) hm hθ hreg hi hj hc (fun _ => le_rfl)
    (fun _ hρ => J.eventually_of_forall fun _ => hρ) h ht ho

/-- An ideal of subsets with a bounded set of labels. -/
def boundedTags (a : I → Cardinal.{u}) (hμ : 0 < μ) : Ideal I where
  Small P := ∃ ρ < μ, ∀ i, P i → a i ≤ ρ
  empty_small := ⟨0,hμ,fun _ h => h.elim⟩
  subset_small := by
    rintro _ _ ⟨ρ,hρ,h⟩ h'
    exact ⟨ρ,hρ,fun i hi => h i (h' i hi)⟩
  union_small := by
    rintro _ _ ⟨ρ,hρ,h⟩ ⟨ξ,hξ,g⟩
    refine ⟨max ρ ξ,max_lt hρ hξ,fun i hi => ?_⟩
    exact hi.elim (fun hi => (h i hi).trans (le_max_left _ _))
      (fun hi => (g i hi).trans (le_max_right _ _))

theorem boundedTags_complete (hμ : 0 < μ) (hσ : σ ≤ μ.ord.cof) :
    SetIdeal.CompleteBelow (boundedTags a hμ) σ := by
  intro X hx f hf
  change ∀ x, ∃ ρ < μ, ∀ i, i ∈ f x → a i ≤ ρ at hf
  choose b hb hd using hf
  refine ⟨⨆ x, b x,iSup_lt_of_lt_cof_ord (hx.trans_le hσ) hb,?_⟩
  intro i hi
  obtain ⟨x,hx⟩ := mem_iUnion.mp hi
  exact (hd x i hx).trans (le_ciSup (f := b) ⟨μ,forall_mem_range.mpr fun x => (hb x).le⟩ x)

/-- Eisworth's continuity theorem, Proposition 1.4.4. The local witnesses
already imply the cofinality bounds at the intermediate cardinals; the
completeness parameter itself need not be regular for the pasting step. -/
theorem GammaRepresentable.continuous (hm : μ.IsSingular) (hθ : θ ≤ μ)
    (hreg : θ.IsRegular) (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ)
    (ht : τ.IsRegular) (hlt : μ < τ)
    (hu : ∀ ρ < μ, ∃ ν < μ, ρ < ν ∧ GammaRepresentable ν θ σ τ) :
    GammaRepresentable μ θ σ τ := by
  obtain ⟨S,c,hS,hf,_⟩ := singular_factors hm
  have h0 := aleph0_pos.trans_le hm.aleph0_le
  let J := boundedTags c h0
  have hj : J.IsProper := by
    rintro ⟨ρ,hρ,h⟩
    obtain ⟨i,hi⟩ := hf.tend _ hρ
    exact (hi i le_rfl).not_ge (h i trivial)
  choose ν hv hl h using fun i => hu _ (hf.below i)
  have hi := hS.trans_lt hhi
  refine GammaRepresentable.compose (ν := ν) (a := fun _ => τ)
    hm hθ hreg hi hj (boundedTags_complete h0 hlo) (fun i => (hv i).le) ?_ h ht
    (constant_tcf ht (hi.trans_le (hθ.trans hlt.le)) hj)
  exact fun ρ hρ => ⟨ρ,hρ,fun i hi => (hl i).le.trans (le_of_not_gt hi)⟩

end InfinitaryCombinatorics.PCF
