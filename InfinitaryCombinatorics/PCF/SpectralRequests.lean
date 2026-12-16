import InfinitaryCombinatorics.PCF.CompleteProjection
import InfinitaryCombinatorics.PCF.UnsplitGenerators

/-!
# Adaptive finite covers for spectral tests

A family of tests is fixed, but no restriction is put on how many
spectral labels must be handled. At each visited generator request the
finite covers of its failed comparison and of each intersection with a
test. Looking at a least covering label *after* the run makes the
comparison mandatory on the fibre and preserves all the test incidences.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X D Y : Type u} {a : I → Cardinal.{u}} {k : X → Cardinal.{u}}
    {G : X → Set I} {κ : Cardinal.{u}}

/-- A finite list of rows both supported by the test and covering its
whole spectrum. -/
theorem finite_spectral_cover (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hk : ∀ μ, Possible a μ → μ ∈ range k) (hg : ∀ x, Generates a (k x) (G x))
    (T : Set I) :
    ∃ F : Finset X, (∀ x ∈ F, OnSupport a T (k x)) ∧
      ∀ θ, OnSupport a T θ → ∃ x ∈ F, OnSupport a (G x) θ := by
  obtain ⟨F,hF,hc⟩ := finite_cover hr hp hk hg T
  refine ⟨F,hF,?_⟩
  rintro θ ⟨U,hu,hn,ht⟩
  have ev := (hu.small_or_compl_small (· ∈ T)).resolve_left hn
  obtain ⟨y,hy,he⟩ := hu.exists_eventually_of_finset_cover (P := fun x i => i ∈ G x) F
    (U.eventually_mono ev fun i h => by simpa using hc h)
  exact ⟨y,hy,U,hu,fun h => hu.not_small_and_compl_small _ ⟨h,he⟩,ht⟩

private def coverRequests (F : Set I → Finset X) (G : X → Set I) (T : D → Set I)
    (A : Y → X → Set I) : List Y → Set X
  | [] => (F univ : Set X)
  | v :: l => ⋃ y : coverRequests F G T A l,
      ((F (G y.val \ A v y.val) : Set X) ∪ ⋃ d, (F (G y.val ∩ T d) : Set X))

private theorem coverRequests_size (hκ : ℵ₀ ≤ κ) (hd : #D ≤ κ)
    (F : Set I → Finset X) (G : X → Set I) (T : D → Set I)
    (A : Y → X → Set I) (l : List Y) : #(coverRequests F G T A l) ≤ κ := by
  have hF (S) : #((F S : Set X)) ≤ κ :=
    (lt_aleph0_iff_finite.mpr (F S).finite_toSet.to_subtype).le.trans hκ
  induction l with
  | nil => exact hF univ
  | cons v l ih =>
    rw [coverRequests]
    apply union_size hκ ih
    intro y
    exact (mk_union_le _ _).trans ((add_le_add (hF _)
      (union_size hκ hd (fun _ => hF _))).trans_eq (add_eq_self hκ))

/-- A request rule with a uniform width bound. Every run with small
failures gives, for any spectral label, one visited successful row
which also registers every test supporting that label. -/
theorem spectral_requests (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hk : ∀ μ, Possible a μ → μ ∈ range k) (hg : ∀ x, Generates a (k x) (G x))
    (hu : ∀ x, UnsplitSpectrum a (G x)) (hκ : ℵ₀ ≤ κ) (hd : #D ≤ κ)
    (T : D → Set I) (A : Y → X → Set I) :
    ∃ C : List Y → Set X, (∀ l, #(C l) ≤ κ) ∧
      ∀ v : ℕ → Y, (∀ n x, (belowIdeal a (k x)).Small (· ∈ (G x \ A (v n) x : Set I))) →
      ∀ θ, Possible a θ → ∃ n, ∃ x ∈ C (pastPairs v n),
        (¬ OnSupport a (A (v n) x)ᶜ θ) ∧
        ∀ d, OnSupport a (T d) θ → OnSupport a (T d) (k x) := by
  classical
  choose F hf lift using finite_spectral_cover hr hp hk hg
  let C := coverRequests F G T A
  refine ⟨C,coverRequests_size hκ hd F G T A,?_⟩
  rintro v hs θ ⟨_,U,hU,hθ⟩
  let P := {ν | ∃ x ∈ visited C v, k x = ν ∧ OnSupport a (G x) θ}
  have hp' : P.Nonempty := by
    obtain ⟨x,hx,h⟩ := lift univ θ ⟨U,hU,hU.isProper,hθ⟩
    exact ⟨k x,x,mem_iUnion.mpr ⟨0,hx⟩,rfl,h⟩
  obtain ⟨ν,⟨x,hx,rfl,h⟩,least⟩ := Cardinal.lt_wf.has_min P hp'
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  refine ⟨n,x,hn,?_,?_⟩
  · rintro ⟨W,hw,ht,hl⟩
    have ew : W.Eventually (· ∈ (G x)) := by_contra fun e => hu x _ h ⟨W,hw,e,hl⟩
    have hdif : OnSupport a (G x \ A (v n) x) θ := by
      refine ⟨W,hw,?_,hl⟩
      exact fun hbad => hw.not_small_and_compl_small _ ⟨hbad,
        W.eventually_and ew ((hw.small_or_compl_small _).resolve_left ht)⟩
    obtain ⟨z,hz,hg'⟩ := lift _ _ hdif
    have hv : z ∈ visited C v := by
      refine mem_iUnion.mpr ⟨n+1,?_⟩
      unfold C
      rw [pastPairs,coverRequests]
      exact mem_iUnion.mpr ⟨⟨x,hn⟩,Or.inl hz⟩
    exact least (k z) ⟨z,hv,rfl,hg'⟩ ((below_iff_onSupport hr).mp (hs n x) _ (hf _ z hz))
  rintro d ⟨W,hw,ht,hl⟩
  have ew : W.Eventually (· ∈ (G x)) := by_contra fun e => hu x _ h ⟨W,hw,e,hl⟩
  have hinter : OnSupport a (G x ∩ T d) θ := by
    refine ⟨W,hw,?_,hl⟩
    exact fun hbad => hw.not_small_and_compl_small _ ⟨hbad,
      W.eventually_and ew ((hw.small_or_compl_small _).resolve_left ht)⟩
  obtain ⟨z,hz,hg'⟩ := lift _ _ hinter
  have hv : z ∈ visited C v := by
    refine mem_iUnion.mpr ⟨n+1,?_⟩
    unfold C
    rw [pastPairs,coverRequests]
    exact mem_iUnion.mpr ⟨⟨x,hn⟩,Or.inr (mem_iUnion.mpr ⟨d,hz⟩)⟩
  have hle : k x ≤ k z := le_of_not_gt (least (k z) ⟨z,hv,rfl,hg'⟩)
  have hh := hf _ z hz
  have he := hle.antisymm (Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp
    (hg x).small _ (hh.mono inter_subset_left)))
  exact he.symm ▸ hh.mono inter_subset_right

end InfinitaryCombinatorics.PCF
