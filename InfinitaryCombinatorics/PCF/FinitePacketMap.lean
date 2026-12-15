import InfinitaryCombinatorics.PCF.RowTailTransfer
import InfinitaryCombinatorics.PCF.CountableRowGap

/-!
# One finite list per level, all horizontal ultrafilters

The choice of replacement columns depends only on the prescribed club,
top label and generator system, not on the horizontal ultrafilter or on
the thinning at each site.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ μ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}

/-- Every replacement is taken at the very same finite successor
height as its source. -/
def packetCoord (p : I → ℕ → I) (i : I) (n : ℕ) : I × ℕ := (p i n,n+1)

/-- Each packet is finite, while its width need not be bounded.
Only sites in the given trace of the top generator carry an obligation. -/
structure FinitePacketMap (k : I → Cardinal.{u}) (C : Set I) (τ : Cardinal.{u})
    (B : Cardinal.{u} → Set (I × ℕ)) (F : ℕ → Set I) (p : I → ℕ → I) : Prop where
  finite : ∀ n, (F n).Finite
  label : ∀ n, ∀ j ∈ F n, (j,n+1) ∈ B τ ∧ finStep (k j) (n+1) < τ ∧
    OnSupport (fun i => finStep (k i) (n+1)) C (finStep (k j) (n+1))
  trace : ∀ i ∈ C, (i,0) ∈ B τ → ∃ m : ℕ, ∀ n ≥ m, p i n ∈ F n ∧
    (i,n+1) ∈ B (finStep (k (p i n)) (n+1))

/-- The finite choices are made before quantifying over horizontal
ultrafilters. Neither an initial-segment closure nor a local bounded
product computation is used. -/
theorem finitePacketMap_exists [Nonempty I] (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (ht : τ < μ)
    (hrow : ∀ n : ℕ, ∀ ν < μ, OnSupport (fun i => finStep (k i) (n+1)) C ν →
      ν ∈ range (fun i => finStep (k i) (n+1))) :
    ∃ F p, FinitePacketMap k C τ B F p := by
  classical
  choose F hf hl hc using fun n => rowTrace_cover hk hp hB ht n (hrow n)
  have ex (i : I) (n : ℕ) : ∃ j : I, i ∈ C → (i,n+1) ∈ B τ →
      j ∈ F n ∧ (i,n+1) ∈ B (finStep (k j) (n+1)) := by
    by_cases h : i ∈ C ∧ (i,n+1) ∈ B τ
    · obtain ⟨j,hj⟩ := hc n i h.1 h.2
      exact ⟨j,fun _ _ => hj⟩
    exact ⟨i,fun hi hmem => (h ⟨hi,hmem⟩).elim⟩
  choose p hq using ex
  obtain ⟨s,hs⟩ := bounded_finStep_height τ
  refine ⟨fun n => {j ∈ F n | s ≤ n},p,fun n => (hf n).subset inter_subset_left,?_,
    fun i hi hmem => ?_⟩
  · intro n j hj
    have hm := (hl n j hj.1).1
    have ho : OnSupport (rowArray k) (B τ) (finStep (k j) (n+1)) :=
      subset_pcfClosure (rowArray_regular hk) _ hm
    exact ⟨hm,lt_of_le_of_ne (Order.lt_succ_iff.mp
      ((below_iff_onSupport (rowArray_regular hk)).mp (hB.generates _).small _ ho))
      (hs n hj.2 _),(hl n j hj.1).2⟩
  obtain ⟨m,hm⟩ := omegaStep_tail (hk i) (rowArray_regular hk)
    (rowArray_progressive hk hp) (hw i) (r := fun n => (i,n+1))
    (fun _ => rfl) (hB.generates _)
  refine ⟨max s m,fun n hn => ?_⟩
  obtain ⟨hj,hj'⟩ := hq i n hi (hB.transitive _ _ hmem (hm _ (max_le_iff.mp hn).2))
  exact ⟨⟨hj,(max_le_iff.mp hn).1⟩,hj'⟩

/-- The top trace of *this* ultrafilter supplies all the sites
required by a fixed packet map. -/
theorem FinitePacketMap.eventually (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ)) :
    U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, p i n ∈ F n ∧
      packetCoord p i n ∈ B τ ∧ (i,n+1) ∈ B (rowArray k (packetCoord p i n)) := by
  let g (i : I) := (i,0)
  have ha := rowArray_regular hk
  have hg (i) : #I < rowArray k (g i) :=
    (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
  have hev := (hu.small_or_compl_small (g ⁻¹' B τ)).resolve_left
    (ultra_generator (a := rowArray k ∘ g) (fun i => ha (g i)) hg
      ((hB.generates _).comap g ha hg) hu ht)
  apply U.eventually_mono (U.eventually_and hc hev)
  intro i hi
  obtain ⟨m,hm⟩ := h.trace i hi.1 hi.2
  exact ⟨m,fun n hn => ⟨(hm n hn).1,(h.label n _ (hm n hn).1).1,(hm n hn).2⟩⟩

/-- All cofinal thinnings, even ones chosen separately at each
site, give the prescribed tcf on one common countable support. -/
theorem FinitePacketMap.tcf (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    {H : I → Set ℕ} (hh : U.Eventually fun i => IsCofinal (H i)) :
    let J := rowTailIdeal U (packetCoord p) H
    J.IsProper ∧ J.Eventually (packetIndex F univ) ∧
      τ.IsRegular ∧ HasTrueCofinality (frame (rowArray k) J) (length τ) := by
  have he := h.eventually hk hp hB hu hc ht
  refine ⟨rowTailIdeal_proper hu.1 hh,rowTailIdeal_eventually.mpr ?_,
    rowTail_tcf hk hp hw hB hu ht (U.eventually_mono he ?_) hh⟩
  · apply U.eventually_mono he
    rintro i ⟨m,hm⟩
    exact ⟨m,fun n hn _ => mem_iUnion₂.mpr
      ⟨n,mem_univ _,p i n,(hm n hn).1,rfl⟩⟩
  rintro i ⟨m,hm⟩
  exact ⟨m,fun n hn => (hm n hn).2⟩

end InfinitaryCombinatorics.PCF
