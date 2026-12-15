import InfinitaryCombinatorics.PCF.GammaNoHoles
import InfinitaryCombinatorics.PCF.SmoothLabels

/-!
# Testing a successor generator on tails below a singular cardinal

The tail argument of Gitik–Schindler–Shelah, Sh:805, Theorem 2.1.
The regular factors need not themselves be singular successors. We only
sample cf μ coordinates from a cofinal set. This avoids assuming that
pp(μ) bounds the spectrum of a large or bounded subproduct below μ.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {S B : Set I} {μ τ δ : Cardinal.{u}}

/-- A cofinal set of factors always sees a spectral label between μ⁺
and pp(μ). The label need not be the largest one seen by the set. -/
theorem cofinal_support_pp (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular)
    (hs : ∀ ξ < μ, ∃ i ∈ S, ξ < a i ∧ a i < μ) :
    ∃ τ, Order.succ μ ≤ τ ∧ τ ≤ pseudopower μ ∧ OnSupport a S τ := by
  obtain ⟨T,b,hT,hb,hp⟩ := singular_factors hm
  choose p hmem hlt hμ using fun t => hs _ (hb.below t)
  have h : Factors (a ∘ p) μ := by
    refine ⟨fun i => hr (p i),hμ,fun ξ hξ => ?_⟩
    obtain ⟨i,hi⟩ := hb.tend _ hξ
    exact ⟨i,fun j hj => (hi j hj).trans (hlt j)⟩
  obtain ⟨τ,U,ht,hu,he,hc⟩ := h.tail_tcf (hT.trans_lt hm.cof_ord_lt)
  have hg : GammaRepresentable μ (Order.succ μ.ord.cof) ℵ₀ τ := by
    refine GammaRepresentable.of_product hm (Order.succ_le_iff.mpr hm.cof_ord_lt)
      (Order.lt_succ_iff.mpr hT.le) h.regular h.below hu.isProper (complete_aleph0 U) ?_ ht hc
    intro ξ hξ
    obtain ⟨i,hi⟩ := h.tend _ hξ
    exact U.eventually_mono (he i) hi
  refine ⟨τ,Order.succ_le_iff.mpr hg.2.1,hg.le_pp.trans_eq (ppGammaStrict_cof hm),?_⟩
  have hw : OnSupport (a ∘ p) univ τ := ⟨U,hu,hu.isProper,hc⟩
  exact ((onSupport_image_local p hr univ
    (fun i _ => (mk_set_le _).trans_lt ((hp i).trans (hlt i)))).mpr hw).mono
      (image_subset_iff.mpr fun i _ => hmem i)

/-- A possible failure of the final-segment conclusion is witnessed by
a single spectral label strictly above μ⁺, both on the original set
and below pp(μ). One need not compute max pcf of that set. -/
theorem Generates.tail_dichotomy (hg : Generates a (Order.succ μ) B)
    (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (S : Set I) :
    (∃ ξ < μ, ∀ i ∈ S, ξ < a i → a i < μ → i ∈ B) ∨
      ∃ τ, Order.succ μ < τ ∧ τ ≤ pseudopower μ ∧ OnSupport a (S \ B) τ := by
  by_cases h : ∃ ξ < μ, ∀ i ∈ S, ξ < a i → a i < μ → i ∈ B
  · exact Or.inl h
  push Not at h
  obtain ⟨τ,hτ,hpp,hw⟩ := cofinal_support_pp (S := S \ B) hm hr
    (fun ξ hξ => by
      obtain ⟨i,hi,hl,hu,hn⟩ := h ξ hξ
      exact ⟨i,⟨hi,hn⟩,hl,hu⟩)
  refine Or.inr ⟨τ,hτ.lt_of_ne ?_,hpp,hw⟩
  rintro rfl
  obtain ⟨U,hu, hn, ht⟩ := hw
  exact hn (U.subset_small (hg.eventually_of_tcf hr hp
    (isRegular_succ hm.aleph0_le) ht) fun _ hi => hi.2)

theorem Generates.tail_of_minimal_pp (hg : Generates a (Order.succ μ) B)
    (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (he : pseudopower μ = Order.succ μ) :
    ∃ ξ < μ, ∀ i, ξ < a i → a i < μ → i ∈ B := by
  rcases hg.tail_dichotomy hm hr hp univ with ⟨ξ,hξ,h⟩ | ⟨_,h,h',_⟩
  · exact ⟨ξ,hξ,fun i => h i trivial⟩
  exact (h.not_ge (h'.trans_eq he)).elim

theorem Generates.tail_of_support (hg : Generates a (Order.succ μ) B)
    (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (he : ∀ τ, OnSupport a S τ → τ ≤ Order.succ μ) :
    ∃ ξ < μ, ∀ i ∈ S, ξ < a i → a i < μ → i ∈ B := by
  rcases hg.tail_dichotomy hm hr hp S with h | ⟨τ,h,_,he'⟩
  · exact h
  exact (h.not_ge (he τ (he'.mono diff_subset))).elim

/-- A probe records the first jump beyond μ⁺ in *every* tail.
The index type below may be empty when the pseudopower is minimal. -/
def PpProbe (a : I → Cardinal.{u}) (μ : Cardinal.{u}) : Prop :=
  Order.succ μ < pseudopower μ → ∀ ξ < μ,
    OnSupport a {i | ξ < a i ∧ a i < μ} (Order.succ (Order.succ μ))

/-- Every singular μ admits a probe of size at most cf μ above an
arbitrary fixed cutoff. This uses the successor endpoint of no holes,
not attainment of the supremum defining pp. -/
theorem pp_probe (hm : μ.IsSingular) (hd : δ < μ) :
    ∃ (X : Type u) (b : X → Cardinal.{u}), #X ≤ μ.ord.cof ∧
      (∀ x, (b x).IsRegular) ∧ (∀ x, δ < b x) ∧ (∀ x, b x < μ) ∧ PpProbe b μ := by
  by_cases he : Order.succ μ < pseudopower μ
  · rw [← ppGammaStrict_cof hm] at he
    obtain ⟨_,_,ht,X,b,J,hX,_,hr,_,hb,hj,_,hτ,hc,_⟩ :=
      (gammaRepresentable_succ_target_iff hm (Order.le_succ μ)).mpr he
    let S := {x | δ < b x}
    let p : S → X := Subtype.val
    have hp : J.Eventually (· ∈ S) := hτ δ hd
    obtain ⟨hk,hw⟩ := restrict_tcf hr hj ht hc hp
    refine ⟨S,b ∘ p,(mk_set_le S).trans (Order.lt_succ_iff.mp hX),
      fun i => hr (p i),fun i => i.property,fun i => hb (p i),?_⟩
    intro _ ξ hξ
    let K := J.restrictAlong p
    have hs : K.Eventually (fun i => ξ < b (p i) ∧ b (p i) < μ) := by
      apply J.subset_small (hτ ξ hξ)
      rintro _ ⟨i,rfl,hn⟩ hl
      exact hn ⟨hl,hb _⟩
    obtain ⟨U,hu,hl⟩ := exists_ultrafilterDual_ideal_extending K hk
    obtain ⟨s⟩ := strict_scale_of_tcf (fun i : S => hr (p i)) hw ht
    exact ⟨U,hu,fun h => hu.not_small_and_compl_small _ ⟨h,hl _ hs⟩,
      tcf_of_scale _ ht ((s.withLargerIdeal U hl).toScale hu.isProper)⟩
  exact ⟨PEmpty.{u+1},fun _ => μ,by simp,fun x => isEmptyElim x,fun x => isEmptyElim x,
    fun x => isEmptyElim x,fun h => (he h).elim⟩

theorem PpProbe.transfer {X : Type u} {b : X → Cardinal.{u}} (h : PpProbe b μ)
    (hr : ∀ i, (a i).IsRegular) (p : X → I) (he : ∀ x, b x = a (p x))
    (hp : ∀ x, #X < b x) : PpProbe a μ := by
  have eq : b = a ∘ p := funext he
  subst b
  intro hu ξ hξ
  exact ((onSupport_image_local p hr _
    (fun x _ => (mk_set_le _).trans_lt (hp x))).mpr (h hu ξ hξ)).mono
      (image_subset_iff.mpr fun _ hi => hi)

/-- The test is uniform over *all* generators at the specified label
once the probe has been included in the product. -/
theorem Generates.tail_iff_pp (hg : Generates a (Order.succ μ) B)
    (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (h : PpProbe a μ) :
    (∃ ξ < μ, ∀ i, ξ < a i → a i < μ → i ∈ B) ↔ pseudopower μ = Order.succ μ := by
  refine ⟨?_,hg.tail_of_minimal_pp hm hr hp⟩
  rintro ⟨ξ,hξ,hb⟩
  refine le_antisymm (le_of_not_gt fun hu => ?_) (ppAt_bounds hm le_rfl).1
  have hw := (h hu _ hξ).mono (show {i | ξ < a i ∧ a i < μ} ⊆ B from
    fun i hi => hb i hi.1 hi.2)
  exact (lt_irrefl _) ((below_iff_onSupport hr).mp hg.small _ hw)

variable {X : Type u} {k : X → Cardinal.{u}}

/-- One progressive product suffices for the tests at all singular
labels in a small list. Both the list and the probes may have
repetitions. The displayed map marks the successor coordinates. -/
theorem simultaneous_pp_probes (hu : ℵ₀ ≤ δ) (hx : #X ≤ δ)
    (hm : ∀ i, (k i).IsSingular) (hd : ∀ i, δ < k i)
    (hc : ∀ i, (k i).ord.cof ≤ δ) :
    ∃ (I : Type u) (a : I → Cardinal.{u}) (r : X → I),
      #I ≤ δ ∧ (∀ i, (a i).IsRegular) ∧ (∀ i, δ < a i) ∧
      (∀ i, a (r i) = Order.succ (k i)) ∧ ∀ i, PpProbe a (k i) := by
  choose T b ht hr hp _hμ hw using fun i => pp_probe (hm i) (hd i)
  let I := X ⊕ (Σ i, T i)
  let a : I → Cardinal.{u} := Sum.elim (fun i => Order.succ (k i)) (fun p => b p.1 p.2)
  have ha : ∀ z, (a z).IsRegular := Sum.rec
    (fun i => isRegular_succ (hm i).aleph0_le) (fun p => hr p.1 p.2)
  have hI : #I ≤ δ := by
    rw [mk_sum,lift_id,lift_id,mk_sigma]
    exact (add_le_add hx ((sum_le_mk_mul_iSup _).trans
      (mul_le_of_le hu hx (ciSup_le' (fun i => (ht i).trans (hc i)))))).trans_eq
      (add_eq_self hu)
  refine ⟨I,a,Sum.inl,hI,ha,?_,fun _ => rfl,?_⟩
  · exact Sum.rec (fun i => (hd i).trans (Order.lt_succ _)) (fun p => hp p.1 p.2)
  intro i
  exact (hw i).transfer ha (fun j => Sum.inr ⟨i,j⟩)
    (fun _ => rfl) (fun j => ((ht i).trans (hc i)).trans_lt (hp i j))

/-- Simultaneous tail tests. For any sublist whose spectrum stays
below kᵢ⁺ (inclusive), the corresponding lower generators eventually
lie inside Bᵢ. This inclusion is literal, not modulo an ideal. -/
theorem pp_cut_table (hu : ℵ₀ ≤ δ) (hx : #X ≤ δ)
    (hm : ∀ i, (k i).IsSingular) (hd : ∀ i, δ < k i)
    (hc : ∀ i, (k i).ord.cof ≤ δ) :
    ∃ (I : Type u) (a : I → Cardinal.{u}) (B : X → Set I),
      #I ≤ δ ∧ (∀ i, (a i).IsRegular) ∧ (∀ i, δ < a i) ∧
      (∀ i, Generates a (Order.succ (k i)) (B i)) ∧
      (∀ i, (∃ ξ < k i, ∀ z, ξ < a z → a z < k i → z ∈ B i) ↔
        pseudopower (k i) = Order.succ (k i)) ∧
      ∀ i (S : Set X),
        (∀ τ, OnSupport (fun j => Order.succ (k j)) S τ → τ ≤ Order.succ (k i)) →
        ∃ ξ < k i, ∀ j ∈ S, ξ < k j → k j < k i → B j ⊆ B i := by
  obtain ⟨I,a,r,hI,hr,hb,he,hw⟩ := simultaneous_pp_probes hu hx hm hd hc
  have hp (i) := hI.trans_lt (hb i)
  obtain ⟨C,h⟩ := smooth_self hr hp
  have hg (i) : Generates a (Order.succ (k i)) (C (r i)) := he i ▸ h.generates (r i)
  refine ⟨I,a,C ∘ r,hI,hr,hb,hg,fun i => (hg i).tail_iff_pp (hm i) hr hp (hw i),?_⟩
  intro i S hs
  have hf (τ) (hτ : OnSupport a (r '' S) τ) : τ ≤ Order.succ (k i) := by
    have h' := (onSupport_image_local r hr S
      (fun j _ => ((mk_set_le _).trans hx).trans_lt (hb (r j)))).mp hτ
    rw [show a ∘ r = fun j => Order.succ (k j) from funext he] at h'
    exact hs _ h'
  obtain ⟨ξ,hξ,hc'⟩ := (hg i).tail_of_support (hm i) hr hp hf
  refine ⟨ξ,hξ,fun j hj hl hu' => ?_⟩
  exact h.transitive (r i) (r j) (r j) (hc' _ (mem_image_of_mem _ hj)
    ((hl.trans (Order.lt_succ _)).trans_eq (he j).symm)
    ((he j).trans_lt ((hm i).isSuccLimit.succ_lt hu'))) rfl

end InfinitaryCombinatorics.PCF
