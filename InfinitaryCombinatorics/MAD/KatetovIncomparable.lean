import InfinitaryCombinatorics.MAD.KatetovSum
import InfinitaryCombinatorics.MAD.NoKatetovTop
import InfinitaryCombinatorics.MAD.OrthogonalRows
import InfinitaryCombinatorics.Characteristics

/-!
# Incomparable MAD ideals

Hrušák–García Ferreira, *Ordering MAD families a la Katětov*, Prop. 2.8
(p. 1341), with the labelled batches of the weak-tight construction.
One whole countable batch pays the reverse requirement. The forward
requirement is the separate image argument in `KatetovDiagonal`. We
also allow finite sets in the ideal: a constant map need not hit the
union of a fixed MAD family.
-/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants SetIdeal

namespace WeakTower
variable {X : SIndex → Set ℕ} {D B : Set (Set ℕ)} {M : Set (Batch X)}

/-- A countable disjoint family in a given infinite set. -/
theorem inside_rows {z : Set ℕ} (hz : z.Infinite) :
    ∃ R : ℕ → Set ℕ, (∀ i, R i ⊆ z) ∧ (∀ i, (R i).Infinite) ∧
      Pairwise (fun i j => Disjoint (R i) (R j)) := by
  let e := hz.natEmbedding _
  let u (n) := (e n).val
  have hu : Function.Injective u := Subtype.val_injective.comp e.injective
  refine ⟨fun i => u '' TightGrid.row i,?_,fun i => (TightGrid.row_infinite i).image hu.injOn,?_⟩
  · rintro _ _ ⟨j,_,rfl⟩
    exact (e j).property
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
  exact Set.disjoint_left.mp (TightGrid.disjoint_rows hij) ha (hu eq ▸ hb)

/-- Block `I(B) ≤K I(A)` in every further AD extension of the stage.
The extension has to remain AD for this direction of positivity. -/
theorem block_reverse (st : Stage D M) (hd : D.Infinite)
    (hx : PositiveSplitters (range X)) (hsa : R0.splittingNumber ≤ almostDisjointnessNumber)
    (hb : MAD B) (f : ℕ → ℕ) :
    ∃ p, Extends D M p ∧ ∀ A, family D (insert p M) ⊆ A → ADFamily A → Blocked A f B := by
  have hu : ¬ InIdeal (family D M) univ :=
    ideal_proper_of_infinite_ad ⟨hd.mono subset_union_left,st.ad⟩
  obtain ⟨y,_,hi,ho,w,hw,hf⟩ := tagged_escape st hx hsa hu
  obtain ⟨s,hs,hy⟩ := large_pullback hb f hi
  obtain ⟨R,hR,hI,hP⟩ := inside_rows hy
  have sub (i : ℕ) : R i ⊆ y := (hR i).trans inter_subset_left
  have mark : ∀ a ∈ range R, ∀ z ⊆ a, z.Infinite →
      ∃ v ⊆ z, v.Infinite ∧ ∃ l ∈ ({w} : Set Word), Follows X l v := by
    rintro _ ⟨i,rfl⟩ z hz iz
    exact ⟨z,Subset.rfl,iz,w,mem_singleton _,hw.mono (hz.trans (sub i))⟩
  let p : Batch X := ⟨range R,countable_range _,{w},countable_singleton _,mark⟩
  have sep : Separate (insert p M) :=
    separate_insert st.sep (Set.disjoint_singleton_left.mpr hf.notMem)
  have eq : family D (insert p M) = range R ∪ family D M := family_insert p
  have ad : ADFamily (family D (insert p M)) := by
    rw [eq]
    constructor
    · rintro _ (⟨i,rfl⟩ | h)
      · exact hI i
      · exact st.ad.1 _ h
    rintro _ (⟨i,rfl⟩ | ha) _ (⟨j,rfl⟩ | hb') ne
    · have he := Set.disjoint_iff_inter_eq_empty.mp (hP (show i ≠ j from fun h => ne (congrArg R h)))
      rw [he]
      exact finite_empty
    · exact (ho _ hb').subset (fun _ h => ⟨sub i h.1,h.2⟩)
    · exact (ho _ ha).subset (fun _ h => ⟨sub j h.2,h.1⟩)
    · exact st.ad.2 _ ha _ hb' ne
  refine ⟨p,⟨ad,sep⟩,fun A hA a => ⟨s,hs,fun small => ?_⟩⟩
  have inj : Function.Injective R := by
    intro i j h
    by_contra ne
    obtain ⟨n,hn⟩ := (hI i).nonempty
    exact Set.disjoint_left.mp (hP ne) hn (h ▸ hn)
  apply infinite_range_of_injective inj
  apply (ideal_traces_finite a small).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨hA (eq.symm ▸ (show R i ∈ range R ∪ family D M from Or.inl (mem_range_self _))),
    (hI i).mono fun _ hn => ⟨(hR i hn).2,hn⟩⟩

end WeakTower

/-- Interleave both directions of the diagonal and all positive-sequence
requirements. Each target can be an arbitrary old MAD family. -/
theorem incomparable_extension {ι : Type} {D : Set (Set ℕ)}
    (hsb : R0.splittingNumber ≤ boundingNumber)
    (ha : R0.AlmostDisjoint D) (hc : D.Countable)
    (B : ι → Set (Set ℕ)) (ht : #ι ≤ 𝔠) (hb : ∀ i, MAD (B i)) :
    ∃ A, D ⊆ A ∧ WeaklyTight A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 ∧
      ∀ i, KatetovIncomparable A (B i) := by
  obtain ⟨X,hx,hy⟩ := joint_splitters
  let U := ι × (ℕ → ℕ)
  let T := (ℕ → Set ℕ) ⊕ (U ⊕ U)
  have hT : #T ≤ 𝔠 := by
    have hf : #(ℕ → ℕ) = 𝔠 := by
      simp only [mk_arrow,lift_id,mk_nat,aleph0_power_aleph0]
    have hs : #(ℕ → Set ℕ) = 𝔠 := by
      simp only [mk_arrow,lift_id,mk_set,mk_nat,two_power_aleph0,continuum_power_aleph0]
    have hu : #U ≤ 𝔠 := by
      simp only [U,mk_prod,lift_id,hf]
      exact (mul_le_mul_left ht _).trans_eq
        ((mul_eq_max aleph0_le_continuum aleph0_le_continuum).trans (max_self _))
    simp only [T,mk_sum,lift_id,hs,add_eq_max aleph0_le_continuum]
    exact max_le le_rfl ((add_le_add hu hu).trans_eq
      ((add_eq_max aleph0_le_continuum).trans (max_self _)))
  let P : T → Set (Set ℕ) → Prop := Sum.elim WeakTower.Meets
    (Sum.elim (fun q => WeakTower.Blocked (B q.1) q.2)
      (fun q A => ADFamily A → WeakTower.Blocked A q.2 (B q.1)))
  haveI : Nonempty T := ⟨Sum.inl (fun _ => ∅)⟩
  have step : ∀ t (M : Set (WeakTower.Batch X)), WeakTower.Stage D M →
      ∃ p, WeakTower.Extends D M p ∧ ∀ A, WeakTower.family D (insert p M) ⊆ A → P t A := by
    rintro (s | (⟨i,f⟩ | ⟨i,f⟩)) M st
    · exact WeakTower.solve st hx hy hsb s
    · exact WeakTower.block st hx hy hsb (hb i) f
    · exact WeakTower.block_reverse st ha.1 hx
        (hsb.trans boundingNumber_le_almostDisjointnessNumber) (hb i) f
  obtain ⟨A,sub,had,hp⟩ := WeakTower.run X hT P ha hc step
  obtain ⟨cs,wt⟩ := WeakTower.meet_all had (fun s => hp (Sum.inl s))
  refine ⟨A,sub,wt,cs,cs.mad,cs.card,fun i => ⟨?_,?_⟩⟩
  · rintro ⟨f,hf⟩
    obtain ⟨s,hs,hn⟩ := (show WeakTower.Blocked (B i) f A from hp (.inr (.inl (i,f))))
    exact hn (hf s hs)
  · rintro ⟨f,hf⟩
    obtain ⟨s,hs,hn⟩ := (show WeakTower.Blocked A f (B i) from hp (.inr (.inr (i,f))) had.2)
    exact hn (hf s hs)

/-- Hrušák–García Ferreira, Prop. 2.8. -/
theorem incomparable_of_b_eq_c (h : boundingNumber = 𝔠) {B : Set (Set ℕ)} (hb : MAD B) :
    ∃ A, MAD A ∧ KatetovIncomparable A B := by
  obtain ⟨D,ha,hc⟩ := countable_seed
  have hsb : R0.splittingNumber ≤ boundingNumber := by
    rw [h,← two_power_aleph0]
    exact splittingNumber_le_continuum
  obtain ⟨A,_,_,_,hm,_,hn⟩ := incomparable_extension hsb ha hc (fun _ : ℕ => B)
    (mk_nat.trans_le aleph0_le_continuum) (fun _ => hb)
  exact ⟨A,hm,hn 0⟩

end InfinitaryCombinatorics.MADTheory
