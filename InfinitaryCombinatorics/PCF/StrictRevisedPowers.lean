import InfinitaryCombinatorics.PCF.ExactRevisedEndpoint
import InfinitaryCombinatorics.PCF.StrongSpectrum

/-!
# The small-product test for exact revised powers

Abraham–Magidor, Cardinal Arithmetic, Theorem 8.8 and Corollary 8.10.
Use the same half-open interval of regular factors for both statements.
The test is necessary as well as sufficient. No cardinal arithmetic
at the endpoint θ is assumed.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X : Type u} {L θ σ M κ ρ ν τ : Cardinal.{u}}

/-- A bound for the σ-complete spectrum on every set of < θ regular
cardinals from [θ,L). Repetitions are not required. -/
def SmallProductTest (L θ σ M : Cardinal.{u}) : Prop :=
  ∀ (I : Type u) (a : I → Cardinal.{u}), #I < θ → Function.Injective a →
    (∀ i, (a i).IsRegular) → (∀ i, θ ≤ a i) → (∀ i, a i < L) →
    ∀ τ, CompletePossible a σ τ → τ ≤ M

/-- A cover already bounds all test products. The argument also
bounds those with repeated factors or a factor equal to #X. -/
theorem StrictCoverBound.product_limit (h : StrictCoverBound X θ θ σ M)
    (hm : #X ≤ M) {I : Type u} {a : I → Cardinal.{u}}
    (hi : #I < θ) (hr : ∀ i, (a i).IsRegular)
    (hl : ∀ i, θ ≤ a i) (hu : ∀ i, a i ≤ #X) (hc : CompletePossible a σ τ) : τ ≤ M := by
  rcases hc.coordinate_or_limit hr (fun i => hi.trans_le (hl i)) with ⟨i,rfl⟩ | ⟨ν,hν,hg⟩
  · exact (hu i).trans hm
  obtain ⟨i,_,hb⟩ := hν.2 0 hν.1
  have hθ := (hl i).trans hb.le
  have hv : ν ≤ #X := by
    by_contra! e
    obtain ⟨j,hj,_⟩ := hν.2 _ e
    exact hj.not_ge (hu j)
  exact (hg.mono (Order.succ_le_iff.mpr hi) le_rfl).le_pp.trans (h.pp_le hθ hv)

theorem StrictCoverBound.product_test (h : StrictCoverBound X θ θ σ M) (hm : #X ≤ M) :
    SmallProductTest #X θ σ M :=
  fun _ _ hi _ hr hl hu _ hc => h.product_limit hm hi hr hl (fun i => (hu i).le) hc

/-- The threshold itself cannot support a representation of this size
and completeness. Smaller representations fit into one power below it;
larger ones restrict to the tested interval. -/
theorem SmallProductTest.gamma_le (h : SmallProductTest L θ σ M)
    (hc : θ.IsRegular ∨ θ.ord.cof < σ) (hp : ∀ r < θ, 2 ^ r ≤ M)
    (hk : ℵ₀ ≤ ρ) (ht : ρ < θ) (hv : ρ < ν) (hl : ν ≤ L)
    (hg : GammaRep ν ρ σ τ) : τ ≤ M := by
  rcases lt_trichotomy ν θ with hn|rfl|hn
  · have hi := hk.trans hv.le
    exact (hg.upper (aleph0_pos.trans_le hi).ne').trans
      ((power_le_power_left (aleph0_pos.trans_le hi).ne' hv.le).trans
        ((power_self_eq hi).le.trans (hp _ hn)))
  · obtain ⟨hlo,hhi⟩ := hg.cof_bounds
    rcases hc with h|h
    · exact ((hhi.trans_lt ht).ne h.cof_ord).elim
    exact (h.not_ge hlo).elim
  obtain ⟨hτ,I,a,J,hi,hin,hr,ha,hj,hc',he,htcf⟩ := hg
  let S := {i | θ < a i}
  obtain ⟨hj',ht'⟩ := restrict_tcf hr hj hτ htcf (S := S) (he θ hn)
  exact h S (fun i => a i.val) ((mk_set_le S).trans_lt (hi.trans_lt ht))
    (hin.comp Subtype.val_injective) (fun _ => hr _) (fun i => i.property.le)
    (fun i => (ha i.val).trans_le hl) τ ⟨hτ,_,hj',complete_restrict hc' S,ht'⟩

/-- Strict in both target and block size, with equality rather than
containment at every union. -/
def StrictExactBound (X : Type u) (θ σ M : Cardinal.{u}) : Prop :=
  ∃ P : Set (Set X), #P ≤ M ∧ (∀ C ∈ P, #C < θ) ∧
    ∀ S : Set X, #S < θ → ∃ F : Set (Set X), F ⊆ P ∧ #F < σ ∧ ⋃₀ F = S

noncomputable def strictExactRevisedPower (L σ θ : Cardinal.{u}) : Cardinal.{u} :=
  sInf {M | StrictExactBound (Point L) θ σ M}

theorem strictExactRevisedPower_spec (hs : 1 < σ) :
    IsLeast {M | StrictExactBound (Point L) θ σ M} (strictExactRevisedPower L σ θ) := by
  let P := {C : Set (Point L) | #C < θ}
  have h : StrictExactBound (Point L) θ σ #P := by
    exact ⟨P,le_rfl,fun C h => h,fun S hS => ⟨{S},singleton_subset_iff.mpr hS,
      by simpa using hs,by simp⟩⟩
  obtain ⟨M,hM,hmin⟩ := Cardinal.lt_wf.has_min {M | StrictExactBound (Point L) θ σ M} ⟨_,h⟩
  have he : IsLeast {M | StrictExactBound (Point L) θ σ M} M :=
    ⟨hM,fun _ h => le_of_not_gt (hmin _ h)⟩
  exact (show strictExactRevisedPower L σ θ = M from he.csInf_eq).symm ▸ he

theorem strictExactRevisedPower_succ :
    strictExactRevisedPower L σ (Order.succ θ) = exactRevisedPower L σ θ := by
  simp only [strictExactRevisedPower,exactRevisedPower,StrictExactBound,
    ExactBound,Order.lt_succ_iff]

theorem StrictExactBound.cover (h : StrictExactBound X θ σ M) :
    StrictCoverBound X θ θ σ M := by
  obtain ⟨P,hP,hb,hc⟩ := h
  refine ⟨P,hP,hb,fun S hS => ?_⟩
  obtain ⟨F,hF,hs,he⟩ := hc S hS
  exact ⟨F,hF,hs,he.ge⟩

theorem StrictExactBound.base (h : StrictExactBound X θ σ M)
    (ht : ℵ₀ ≤ θ) (hl : θ < #X) : #X ≤ M := by
  obtain ⟨P,hP,hb,hc⟩ := h.cover
  have h1 : CoverBound X θ 1 σ M := ⟨P,hP,fun C hC => (hb C hC).le,
    fun S hS => hc S (hS.trans_lt (one_lt_aleph0.trans_le ht))⟩
  exact h1.base ht hl le_rfl

/-- Use one exact basis for each smaller size; the blocks also
have to stay strictly below θ. -/
theorem strictExactBound_of_smaller (ht : ℵ₀ < θ) (hm : θ ≤ M)
    (h : ∀ ρ, ℵ₀ ≤ ρ → ρ < θ → ExactBound X ρ σ M) : StrictExactBound X θ σ M := by
  let f (i : Point θ) := max ℵ₀ (Ordinal.ToType.mk.symm i).val.card
  have hf (i) : f i < θ := max_lt ht (lt_ord.mp (Ordinal.ToType.mk.symm i).property)
  choose P hp hs hc using fun i => h _ (le_max_left _ _) (hf i)
  refine ⟨⋃ i, P i,union_size (ht.le.trans hm) ((mk_ord_toType θ).trans_le hm) hp,?_,?_⟩
  · intro C hC
    obtain ⟨i,hi⟩ := mem_iUnion.mp hC
    exact (hs i C hi).trans_lt (hf i)
  intro S hS
  let i : Point θ := Ordinal.ToType.mk ⟨(#S).ord,ord_lt_ord.mpr hS⟩
  have hi : #S ≤ f i := by simp [f,i]
  obtain ⟨F,hF,hk,he⟩ := hc i S hi
  exact ⟨F,hF.trans (subset_iUnion _ i),hk,he⟩

theorem SmallProductTest.exact_below (h : SmallProductTest #X θ σ M)
    (ht : ℵ₀ < θ) (hl : θ < #X) (hm : #X ≤ M) (hs : σ.IsRegular) (hu : ℵ₀ < σ)
    (hc : θ.IsRegular ∨ θ.ord.cof < σ) (hp : ∀ r < θ, 2 ^ r ≤ M) :
    StrictExactBound X θ σ M := by
  apply strictExactBound_of_smaller ht (hl.le.trans hm)
  intro ρ hk hρ
  obtain ⟨P,hP,hb,hcov⟩ := cover_of_gamma hk le_rfl (hρ.trans hl) hs hu hm
    (fun _ hv hL _ hg => h.gamma_le hc hp hk hρ hv hL hg)
  exact exactBound_of_power (ht.le.trans (hl.le.trans hm)) hP
    (fun C hC => hp _ ((hb C hC).trans_lt hρ)) hcov

/-- Characterize a numerical bound for L^[σ,<θ]. The test over
[θ,L) is unchanged if the upper endpoint is included by
`StrictCoverBound.product_limit`. -/
theorem strictExactRevisedPower_le_iff_test (ht : ℵ₀ < θ) (hl : θ < L)
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hc : θ.IsRegular ∨ θ.ord.cof < σ)
    (hp : ∀ r < θ, 2 ^ r ≤ M) :
    strictExactRevisedPower L σ θ ≤ M ↔ L ≤ M ∧ SmallProductTest L θ σ M := by
  have e : #(Point L) = L := mk_ord_toType _
  have hx := hl.trans_eq e.symm
  have h := strictExactRevisedPower_spec (L := L) (θ := θ) (one_lt_aleph0.trans hu)
  constructor
  · intro hm
    have hbase := (StrictExactBound.base h.1 ht.le hx).trans hm
    obtain ⟨P,hP,hb,hcov⟩ := StrictExactBound.cover h.1
    have cover : StrictCoverBound (Point L) θ θ σ M := ⟨P,hP.trans hm,hb,hcov⟩
    exact ⟨e.symm.trans_le hbase,by rw [← e]; exact cover.product_test hbase⟩
  rintro ⟨hm,htest⟩
  have test : SmallProductTest #(Point L) θ σ M := by rw [e]; exact htest
  exact h.2 (test.exact_below ht hx (e.trans_le hm) hs hu hc hp)

/-- At low cofinality, the same characterization also
includes targets of size θ. Only powers strictly below θ enter. -/
theorem exactRevisedPower_le_iff_test (ht : ℵ₀ < θ) (hl : θ < L)
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hc : θ.ord.cof < σ)
    (hp : ∀ r < θ, 2 ^ r ≤ M) :
    exactRevisedPower L σ θ ≤ M ↔ L ≤ M ∧ SmallProductTest L θ σ M := by
  have e : #(Point L) = L := mk_ord_toType _
  have hx := hl.trans_eq e.symm
  rw [exactRevisedPower_le_iff (one_lt_aleph0.trans hu)]
  constructor
  · intro h
    have hm := h.base (one_lt_aleph0.le.trans ht.le)
    have cover := (strictCoverBound_succ_iff.mpr h.cover).shrink_limit
      ht.le hs hc (hx.le.trans hm)
    obtain ⟨P,hP,hb,hcov⟩ := cover
    have H : StrictCoverBound (Point L) θ θ σ M :=
      ⟨P,hP,hb,fun S hS => hcov S (Order.lt_succ_iff.mpr hS.le)⟩
    exact ⟨e.symm.trans_le hm,by rw [← e]; exact H.product_test hm⟩
  rintro ⟨hm,htest⟩
  have test : SmallProductTest #(Point L) θ σ M := by rw [e]; exact htest
  have H := test.exact_below ht hx (e.trans_le hm) hs hu (Or.inr hc) hp
  obtain ⟨P,hP,hb,hcov⟩ := H.cover.include_limit ht.le hs hc
  exact exactBound_of_power (ht.le.trans (hl.le.trans hm)) hP
    (fun C hC => hp _ (hb C hC)) (fun S hS => hcov S (Order.lt_succ_iff.mpr hS))

/-- Abraham–Magidor 8.8, with the converse. -/
theorem strictExactRevisedPower_eq_iff (ht : θ.IsRegular) (hl : θ < L)
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ < θ) (hp : ∀ r < θ, 2 ^ r ≤ L) :
    strictExactRevisedPower L σ θ = L ↔ SmallProductTest L θ σ L := by
  have e : #(Point L) = L := mk_ord_toType _
  have h := strictExactRevisedPower_spec (L := L) (θ := θ) (one_lt_aleph0.trans hu)
  have low := e.symm.trans_le (StrictExactBound.base h.1 ht.aleph0_le (hl.trans_eq e.symm))
  rw [le_antisymm_iff,strictExactRevisedPower_le_iff_test (hu.trans hst) hl hs hu
    (Or.inl ht) hp]
  simp [low]

/-- Abraham–Magidor 8.10, with the converse. The factor L is
not required in the input test. -/
theorem exactRevisedPower_eq_iff (hc : θ.ord.cof < σ) (hl : θ < L)
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ < θ) (hp : ∀ r < θ, 2 ^ r ≤ L) :
    exactRevisedPower L σ θ = L ↔ SmallProductTest L θ σ L := by
  have e : #(Point L) = L := mk_ord_toType _
  have h := exactRevisedPower_spec (L := L) (θ := θ) (one_lt_aleph0.trans hu)
  have low := e.symm.trans_le (ExactBound.base h.1 (one_lt_aleph0.le.trans (hu.trans hst).le))
  rw [le_antisymm_iff,exactRevisedPower_le_iff_test (hu.trans hst) hl hs hu hc hp]
  simp [low]

end InfinitaryCombinatorics.PCF
