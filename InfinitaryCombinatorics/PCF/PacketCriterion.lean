import InfinitaryCombinatorics.PCF.FiniteRowUltras

/-!
# The exact obstruction to a finite row packet

Under the global finite-row inclusion from Sh:805, Theorem 2.7,
the existence of a finite packet does not depend on a particular
smooth system. It is equivalent to excluding all terminal escapes
for this row at this cut.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} [LinearOrder I] {μ : Cardinal.{u}} {k : I → Cardinal.{u}}
  {B : Cardinal.{u} → Set (I × ℕ)} {C : Set I} {i ε : I} {n r : ℕ}

/-- A packet excludes any terminal jump on this row. No global
spectrum condition is needed in this direction. -/
theorem RowPacket.no_escape (h : RowPacket k B C i n ε r) (he : ε < i)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #I < k j) (hB : JechSystem (rowArray k) B) :
    ¬ RowEscape k C i n := by
  rintro ⟨ν,⟨_,U,hu,hs,hterm,ht⟩,hν⟩
  let p (j : I) := (j,n+1)
  let f (j : I) := finStep (k j) (n+1)
  let T (m : ℕ) := p ⁻¹' B (finStep (k i) (m+1))
  have hsmall (m) : U.Small (· ∈ (T m)) := by
    by_contra hn
    have hon : OnSupport f (T m) ν := ⟨U,hu,hn,ht⟩
    have hg : Generates f (finStep (k i) (m+1)) (T m) :=
      (hB.generates _).comap p (rowArray_regular hk)
        (fun j => (hp j).trans (lt_finStep_succ _ _))
    have hle := (below_iff_onSupport (a := f) (fun j => finStep_regular (hk j) n)).mp
      hg.small ν hon
    exact (hν.trans (Order.lt_succ_iff.mp hle)).not_gt
      ((finStep_lt_omegaStep _ _).trans (lt_finStep_succ _ _))
  have hfin (s : ℕ) : U.Small (fun j => ∃ m ≤ s, j ∈ T m) := by
    induction s with
    | zero =>
      apply U.subset_small (hsmall 0)
      rintro j ⟨m,hm,hj⟩
      rwa [← Nat.eq_zero_of_le_zero hm]
    | succ s ih =>
      apply U.subset_small (U.union_small ih (hsmall (s+1)))
      rintro j ⟨m,hm,hj⟩
      rcases hm.eq_or_lt with heq|hlt
      · exact Or.inr (heq ▸ hj)
      exact Or.inl ⟨m,Nat.le_of_lt_succ hlt,hj⟩
  apply hu.not_small_and_compl_small _ ⟨hfin r,?_⟩
  apply U.eventually_mono (U.eventually_and hs (hterm ε he))
  intro j hj
  obtain ⟨m,_,hm,hj'⟩ := h j hj.1.1 hj.2 hj.1.2
  exact ⟨m,hm,hj'⟩

/-- Exact terminal test for finite packets. The bound r and the
cutoff ε may depend on the chosen system; their existence does not. -/
theorem rowPacket_iff_no_escape (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #I < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hB : JechSystem (rowArray k) B)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (hm : μ.IsSingular) (hb : omegaStep (k i) < μ)
    (hrow : ∀ τ < μ, OnSupport (fun j => finStep (k j) (n+1)) C τ →
      τ ∈ range (fun j => finStep (k j) (n+1))) :
    (∃ ε < i, ∃ r, RowPacket k B C i n ε r) ↔ ¬ RowEscape k C i n := by
  refine ⟨fun ⟨_,he,_,h⟩ => h.no_escape he hk hp hB,fun hn => ?_⟩
  apply rowPacket_of_labels hk hp hg hc hB hi hs
  intro T hT ν hν
  have ht := rowCutTcf_of_tail hk hp hg hs hT hν
  have hv := lt_of_not_ge (fun hle => hn ⟨ν,ht,hle⟩)
  have hsize : #(univ : Set T) < k i := mk_univ.trans_lt ((mk_set_le T).trans_lt (hp i))
  have hΓ := hν.representable hs hsize (fun j => finStep_regular (hk j.val) n)
    (fun j => finStep_lt (hg (hT j.property).2) hs _) le_rfl
  exact finite_level_of_row hs hΓ.2.1 hv (hrow _ (hv.trans (finStep_lt hb hm _)) ht.onSupport)

end InfinitaryCombinatorics.PCF
