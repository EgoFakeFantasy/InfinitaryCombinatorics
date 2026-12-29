import InfinitaryCombinatorics.MAD.DenseSmall
import InfinitaryCombinatorics.MAD.PastedMod

/-!
# Preserving cardinality under simultaneous pasting

Use one ordinary almost disjoint family of row indices on both sides.
A seed on either side is required to stay positive on every infinite
collection of rows. For each cut into whole rows, every index set then
contributes an infinite trace, and distinct index sets cannot contribute
the same trace.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal

namespace DenseSmall
variable {J K L M : SetIdeal ℕ} {C : ℕ → Set ℕ}

private theorem finite_common_rows (fin : ∀ n, (C n).Finite)
    (dis : Pairwise fun i j => Disjoint (C i) (C j))
    {d e : Set ℕ} (few : (d ∩ e).Finite) :
    ((⋃ n ∈ d, C n) ∩ (⋃ n ∈ e, C n)).Finite := by
  apply (few.biUnion fun n _ => fin n).subset
  intro x hx
  obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp hx.1
  obtain ⟨j,hj,xj⟩ := mem_iUnion₂.mp hx.2
  have eq : i = j := by_contra fun ne => disjoint_left.mp (dis ne) xi xj
  subst j
  exact mem_iUnion₂.mpr ⟨i,⟨hi,hj⟩,xi⟩

/-- One extension works for all restrictions containing infinitely
many whole rows from any given member of the index family. -/
theorem extend_rows (dense : DenseSmall J L) (hj : Admissible J)
    (fin : ∀ n, (C n).Finite) (dis : Pairwise fun i j => Disjoint (C i) (C j))
    {S : Set ℕ} (small : L.Small (· ∈ S))
    (live : ∀ d : Set ℕ, d.Infinite → Positive J (S ∩ ⋃ n ∈ d, C n))
    {D : Set (Set ℕ)} (ad : ADFamily D) :
    ∃ A, MaximalMod J A ∧ SmallFamily L A ∧
      ∀ d ∈ D, ∀ U : Set ℕ, {n ∈ d | C n ⊆ U}.Infinite →
        ∃ V ∈ restrictMod J A U, V.Infinite ∧ V ⊆ ⋃ n ∈ d, C n := by
  let F (d : Set ℕ) := S ∩ ⋃ n ∈ d, C n
  have pair : ADMod J (F '' D) := by
    constructor
    · rintro _ ⟨d,hd,rfl⟩
      exact live d (ad.1 d hd)
    rintro _ ⟨d,hd,rfl⟩ _ ⟨e,he,rfl⟩ ne
    have few := ad.2 d hd e he (fun h => ne (congrArg F h))
    exact hj.finite_small ((finite_common_rows fin dis few).subset
      fun _ hx => ⟨hx.1.2,hx.2.2⟩)
  have sm : SmallFamily L (F '' D) := by
    rintro _ ⟨d,_,rfl⟩
    exact L.subset_small small fun _ hx => hx.1
  obtain ⟨A,inc,max,sa⟩ := dense.extend pair sm
  refine ⟨A,max,sa,fun d hd U many => ?_⟩
  have pos : Positive J (F d ∩ U) := by
    intro bad
    apply live _ many
    apply J.subset_small bad
    intro x hx
    obtain ⟨n,⟨nd,sub⟩,xn⟩ := mem_iUnion₂.mp hx.2
    exact ⟨⟨hx.1,mem_iUnion₂.mpr ⟨n,nd,xn⟩⟩,sub xn⟩
  exact ⟨F d ∩ U,⟨pos,F d,inc (mem_image_of_mem F hd),rfl⟩,
    fun ht => pos (hj.finite_small ht),fun _ m => m.1.2⟩

/-- Two fixed maximal families suffice for every cut into whole rows.
Their auxiliary ideals and the two sets supplying the seeds may differ. -/
theorem exists_pasted_continuum (left : DenseSmall J L) (right : DenseSmall K M)
    (hj : Admissible J) (hk : Admissible K)
    (fin : ∀ n, (C n).Finite) (dis : Pairwise fun i j => Disjoint (C i) (C j))
    {S T : Set ℕ} (ls : L.Small (· ∈ S)) (rs : M.Small (· ∈ T))
    (lp : ∀ d : Set ℕ, d.Infinite → Positive J (S ∩ ⋃ n ∈ d, C n))
    (rp : ∀ d : Set ℕ, d.Infinite → Positive K (T ∩ ⋃ n ∈ d, C n)) :
    ∃ A B, MaximalMod J A ∧ MaximalMod K B ∧ SmallFamily L A ∧ SmallFamily M B ∧
      ∀ U : Set ℕ, (∀ n, C n ⊆ U ∨ C n ⊆ Uᶜ) → #(pasteMod J K A B U) = 𝔠 := by
  obtain ⟨D,md,card⟩ := spectrum_max.1
  have ad := md.1.2
  obtain ⟨A,ma,sa,hitA⟩ := left.extend_rows hj fin dis ls lp ad
  obtain ⟨B,mb,sb,hitB⟩ := right.extend_rows hk fin dis rs rp ad
  refine ⟨A,B,ma,mb,sa,sb,fun U cut => ?_⟩
  have pick (d : D) : ∃ V ∈ pasteMod J K A B U, V.Infinite ∧ V ⊆ ⋃ n ∈ d.val, C n := by
    have many : ({n ∈ d.val | C n ⊆ U} ∪ {n ∈ d.val | C n ⊆ Uᶜ}).Infinite :=
      (ad.1 _ d.property).mono fun n hn =>
        (cut n).imp (fun l => ⟨hn,l⟩) (fun r => ⟨hn,r⟩)
    rcases infinite_union.mp many with l | r
    · obtain ⟨V,mem,good⟩ := hitA _ d.property U l
      exact ⟨V,Or.inl mem,good⟩
    obtain ⟨V,mem,good⟩ := hitB _ d.property Uᶜ r
    exact ⟨V,Or.inr mem,good⟩
  choose V mem inf sub using pick
  let f (d : D) : pasteMod J K A B U := ⟨V d,mem d⟩
  have inj : Function.Injective f := by
    intro d e eq
    have same : V d = V e := congrArg Subtype.val eq
    by_contra ne
    have few := ad.2 _ d.property _ e.property (fun h => ne (Subtype.ext h))
    exact inf d ((finite_common_rows fin dis few).subset
      fun x hx => ⟨sub d hx,sub e (same ▸ hx)⟩)
  refine le_antisymm ?_ (card.ge.trans (mk_le_of_injective inj))
  simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le (pasteMod J K A B U)

end DenseSmall
end InfinitaryCombinatorics.MADTheory
