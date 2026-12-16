import InfinitaryCombinatorics.MAD.PsiRemainder
import InfinitaryCombinatorics.MAD.BranchMatching
import InfinitaryCombinatorics.MAD.FiniteGrouping

/-!
# Mrówka's MAD family in ZFC

Hrušák, *Almost disjoint families and topology*, Definition 9 and
Theorem 16. Instead of two successive pairings (first partitioners,
then interval-valued functions), use one list of pairs of natural
traces. A genuine point of the Stone–Čech remainder has uncountably
many branch hits in each neighbourhood. Matching one pair from two
such neighbourhoods contradicts disjointness of their closures.
-/
namespace InfinitaryCombinatorics.TBE.PsiSpace
open Set Cardinal MADTheory Invariants

/-- Definition 9, with the actual Stone–Čech unit. -/
def Mrowka (A : Set (Set ℕ)) := MAD A ∧ ∃ x, remainder A = {x}

variable {A : Set (Set ℕ)}

theorem positive_at_remainder (ha : ADFamily A) {x : PsiBeta A} (m : x ∈ remainder A)
    {U : Set (PsiBeta A)} (hu : IsOpen U) (h : x ∈ U) :
    ¬ InIdeal A (nat ⁻¹' (stoneCechUnit ⁻¹' U)) := by
  intro i
  obtain ⟨K,c,t⟩ := compact_hull i
  have d := denseRange_stoneCechUnit.comp (denseRange_nat ha.1) continuous_stoneCechUnit
  have l : (stoneCechUnit ∘ nat) '' ((stoneCechUnit ∘ nat) ⁻¹' U) ⊆ stoneCechUnit '' K := by
    rintro _ ⟨n,q,rfl⟩
    exact mem_image_of_mem _ (t (mem_image_of_mem _ q))
  have z := (d.subset_closure_image_preimage_of_isOpen hu).trans
    (closure_minimal l (c.image continuous_stoneCechUnit).isClosed)
  exact m (image_subset_range _ _ (z h))

theorem point_in_lift_closure {a : A} {U : Set (PsiBeta A)}
    (h : (nat ⁻¹' (stoneCechUnit ⁻¹' U) ∩ a.val).Infinite) :
    stoneCechUnit (point a) ∈ closure U := by
  apply (closure_minimal _ (isClosed_closure.preimage continuous_stoneCechUnit))
    ((point_mem_closure_iff a).mpr h)
  rintro _ ⟨n,m,rfl⟩
  exact subset_closure m

/-- It is essential here that *every* final row contains a branch. -/
theorem many_at_remainder (ha : MAD A) (row : ∀ a ∈ A, ∃ w, Branch.row w ⊆ a)
    {x : PsiBeta A} (m : x ∈ remainder A)
    {U : Set (PsiBeta A)} (hu : IsOpen U) (h : x ∈ U) :
    ¬ (Branch.hits (nat ⁻¹' (stoneCechUnit ⁻¹' U))).Countable := by
  obtain ⟨V,hv,sub,cl,_⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton hu (singleton_subset_iff.mpr h)
  let s : Set ℕ := nat ⁻¹' (stoneCechUnit ⁻¹' V)
  let t : Set ℕ := nat ⁻¹' (stoneCechUnit ⁻¹' U)
  have pos : ¬ InIdeal A s := positive_at_remainder ha.1.2 m hv (sub rfl)
  intro hc
  let T := traces A s
  have f (a : T) : ∃ w ∈ Branch.hits t, Branch.row w ⊆ a.val := by
    obtain ⟨w,l⟩ := row a.val a.property.1
    let p : A := ⟨a.val,a.property.1⟩
    have ne : stoneCechUnit (point p) ∈ U := cl (point_in_lift_closure
      (a := p) (U := V) a.property.2)
    have e : (a.val \ t).Finite := (hu.preimage continuous_stoneCechUnit) p ne
    exact ⟨w,by apply ((Branch.infinite w).diff e).mono; exact (fun _ z =>
      ⟨not_not.mp (fun v => z.2 ⟨l z.1,v⟩),z.1⟩),l⟩
  choose g hg bg using f
  have inj : Function.Injective g := by
    intro a b r
    by_contra d
    exact (Branch.infinite (g a)) ((ha.1.2.2 _ a.property.1 _ b.property.1
      (fun e => d (Subtype.ext e))).subset fun n q => ⟨bg a q,bg b (r ▸ q)⟩)
  have cc : #T ≤ ℵ₀ := (mk_le_of_injective (show Function.Injective
      (fun a => (⟨g a,hg a⟩ : Branch.hits t)) from
        fun _ _ e => inj (congrArg Subtype.val e))).trans (le_aleph0_iff_set_countable.mpr hc)
  obtain ⟨b,_,bi,bo⟩ := escape_of_small_traces ha.1.2 pos (cc.trans_lt
    (aleph0_lt_boundingNumber.trans_le boundingNumber_le_almostDisjointnessNumber))
  obtain ⟨a,u,i⟩ := ha.2 _ bi
  exact i (bo _ u)

/-- Hit two uncountable tests on the very same final row. -/
def CrossHits (A : Set (Set ℕ)) :=
  ∀ s t, ¬ (Branch.hits s).Countable → ¬ (Branch.hits t).Countable →
    ∃ a ∈ A, (s ∩ a).Infinite ∧ (t ∩ a).Infinite

theorem mrowka_of_cross_hits (ha : MAD A) (row : ∀ a ∈ A, ∃ w, Branch.row w ⊆ a)
    (pairs : CrossHits A) : Mrowka A := by
  obtain ⟨x,hx⟩ := remainder_nonempty ha.1
  refine ⟨ha,x,Subset.antisymm ?_ (singleton_subset_iff.mpr hx)⟩
  intro y hy
  change y = x
  by_contra d
  obtain ⟨U,u,p,V,v,q,dis⟩ := exists_open_nhds_disjoint_closure d
  obtain ⟨a,m,h,k⟩ := pairs _ _ (many_at_remainder ha row hy p u) (many_at_remainder ha row hx q v)
  exact disjoint_left.mp dis (point_in_lift_closure (a := ⟨a,m⟩) (U := U) h)
    (point_in_lift_closure (a := ⟨a,m⟩) (U := V) k)

namespace Branch

/-- Assign all the extra members of any MAD extension to branch labels,
at most one extra per branch. -/
theorem row_labels (full : family univ ⊆ A) :
    ∃ r : A → Real, (∀ y, {a | r a = y}.Finite) ∧
      ∀ x, ∃ a : A, a.val = row x ∧ r a = x := by
  classical
  let b : Real → A := fun x => ⟨row x,full (mem_image_of_mem _ (mem_univ _))⟩
  have bi : Function.Injective b := fun _ _ e => injective (congrArg Subtype.val e)
  have sm : #A ≤ #Real := by
    simp only [Real,mk_arrow,lift_id,mk_bool,mk_nat,two_power_aleph0]
    exact (mk_set_le _).trans_eq mk_set_nat
  obtain ⟨e⟩ := (show Nonempty (A ↪ Real) from sm)
  let r (a : A) := if a ∈ range b then Function.invFun b a else e a
  refine ⟨r,?_,fun x => ⟨b x,rfl,?_⟩⟩
  · intro y
    refine (((finite_singleton y).preimage e.injective.injOn).insert (b y)).subset ?_
    intro a h
    change r a = y at h
    by_cases m : a ∈ range b
    · obtain ⟨x,rfl⟩ := m
      have xy : x = y := by
        simpa only [r,if_pos (mem_range_self (f := b) x),Function.leftInverse_invFun bi x] using h
      exact Or.inl (congrArg b xy)
    exact Or.inr (show e a = y by simpa only [r,if_neg m] using h)
  simp only [r,if_pos (mem_range_self (f := b) x),Function.leftInverse_invFun bi x]

theorem match_extension (ha : MAD A) (full : family univ ⊆ A) :
    ∃ B, MAD B ∧ #B = 𝔠 ∧ (∀ a ∈ B, ∃ w, row w ⊆ a) ∧ CrossHits B := by
  obtain ⟨f,fin,cross,paired⟩ := simultaneous_matching
  obtain ⟨r,small,wit⟩ := row_labels full
  let q := f ∘ r
  have fq (y) : {a | q a = y}.Finite :=
    ((fin y).biUnion fun x _ => small x).subset fun a e => mem_iUnion₂.mpr ⟨r a,e,rfl⟩
  have factor (x : Real) : row x ⊆ Grouping.block q (f x) ∧ f x ∈ range q := by
    obtain ⟨a,k,h⟩ := wit x
    have eq : q a = f x := congrArg f h
    exact ⟨by rw [← k,← eq]; exact Grouping.row_subset q a, ⟨a,eq⟩⟩
  refine ⟨Grouping.family q,Grouping.mad q fq ha,?_,?_,?_⟩
  · apply le_antisymm ((mk_set_le _).trans_eq mk_set_nat)
    unfold Grouping.family
    rw [mk_image_eq_of_injOn _ _ (Grouping.injOn q fq ha.1.2)]
    exact cross.trans (mk_le_mk_of_subset (by rintro _ ⟨x,rfl⟩; exact (factor x).2))
  · rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨_,(factor (r a)).1⟩
  intro s t hs ht
  obtain ⟨x,l,y,u,e⟩ := paired _ _ hs ht
  have ky : row y ⊆ Grouping.block q (f x) := by rw [e]; exact (factor y).1
  exact ⟨_,mem_image_of_mem _ (factor x).2,
    by apply (show (s ∩ row x).Infinite from l).mono; exact (fun _ w => ⟨w.1,(factor x).1 w.2⟩),
    by apply (show (t ∩ row y).Infinite from u).mono; exact (fun _ w => ⟨w.1,ky w.2⟩)⟩

end Branch

/-- Mrówka's theorem (Hrušák, Theorem 16). The constructed MAD family
has continuum size and singleton Stone–Čech remainder. -/
theorem exists_mrowka : ∃ A, Mrowka A ∧ #A = 𝔠 := by
  have hi : (Branch.family univ).Infinite :=
    infinite_univ.image Branch.injective.injOn
  obtain ⟨M,k,m⟩ := exists_mad_extension ⟨hi,Branch.ad _⟩
  obtain ⟨A,ha,hc,w,t⟩ := Branch.match_extension m k
  exact ⟨A,mrowka_of_cross_hits ha w t,hc⟩

end InfinitaryCombinatorics.TBE.PsiSpace
