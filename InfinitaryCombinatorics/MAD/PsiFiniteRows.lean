import InfinitaryCombinatorics.MAD.PsiStarRows
import InfinitaryCombinatorics.PCF.SmallIntervalCover

/-!
# Covers of countable supports and finite-row obstruction numbers

Tsaban, Propositions 1.8 and 2.3, lower bounds. Even infinitely
many inclusions of rows suffice to contain a prescribed countable
support, provided we arrange that the test rows increase.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace.Stars

open Set Cardinal Invariants PCF

def TableFamily (d : Test) {X : Type} (F : Set (Table X)) : Prop :=
  ∀ g : Table X, ∃ f ∈ F, Block d fun n => g n ⊆ f n

noncomputable def supportCof (X : Type) : Cardinal :=
  Order.cof (FixedSets X ℵ₀)

def support {X : Type} (f : Table X) := ⋃ n, (f n : Set X)

variable {X : Type} {d : Test} {F : Set (Table X)}

theorem support_countable (f : Table X) : (support f).Countable :=
  countable_iUnion fun n => (f n).finite_toSet.countable

theorem sweep {S : Set X} (hc : S.Countable) :
    ∃ g : Table X, ∀ x ∈ S, ∃ N, ∀ n ≥ N, x ∈ g n := by
  classical
  rcases S.eq_empty_or_nonempty with rfl|ne
  · exact ⟨fun _ => ∅,by simp⟩
  obtain ⟨e,rfl⟩ := hc.exists_eq_range ne
  refine ⟨fun n => (Finset.range (n+1)).image e,?_⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨i,fun n l => Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le l),rfl⟩⟩

theorem supportCof_iff [Infinite X] {κ : Cardinal} :
    supportCof X ≤ κ ↔ ∃ R : Set (Set X), #R ≤ κ ∧ (∀ C ∈ R, C.Countable) ∧
      ∀ S : Set X, S.Countable → ∃ C ∈ R, S ⊆ C := by
  unfold supportCof
  rw [fixedSets_cof le_rfl (aleph0_le_mk X)]
  have calc' := covSize_spec (X := X) (κ := ℵ₀) le_rfl one_lt_two
  constructor
  · intro h
    obtain ⟨R,size,sm,cover⟩ := (cover_iff_blocks le_rfl (aleph0_le_mk X)).mp calc'.1
    exact ⟨R,size.trans h,fun c m => le_aleph0_iff_set_countable.mp (sm c m),
      fun s cs => cover s (le_aleph0_iff_set_countable.mpr cs)⟩
  rintro ⟨R,size,sm,cover⟩
  exact calc'.2 ((cover_iff_blocks le_rfl (aleph0_le_mk X)).mpr
    ⟨R,size,fun c m => le_aleph0_iff_set_countable.mpr (sm c m),
      fun s hs => cover s (le_aleph0_iff_set_countable.mp hs)⟩)

theorem TableFamily.support_bound [Infinite X] (h : TableFamily d F) :
    supportCof X ≤ #F := by
  apply supportCof_iff.mpr
  refine ⟨support '' F,mk_image_le,?_,?_⟩
  · rintro _ ⟨f,_,rfl⟩
    exact support_countable f
  intro S cs
  obtain ⟨g,hg⟩ := sweep cs
  obtain ⟨f,m,hf⟩ := h g
  refine ⟨_,mem_image_of_mem _ m,fun x hx => ?_⟩
  obtain ⟨N,k⟩ := hg x hx
  obtain ⟨n,l,sub⟩ := hf.often N
  exact mem_iUnion.mpr ⟨n,sub (k n l)⟩

theorem TableFamily.scale_bound [Infinite X] (h : TableFamily d F) :
    threshold d ≤ #F := by
  let e : ℕ ↪ X := _root_.Infinite.natEmbedding X
  let r := Function.invFun e
  let p (f : Table X) (n : ℕ) := (f n).sup r
  have hit : CounterFamily d (p '' F) := by
    intro g
    obtain ⟨f,m,b⟩ := h (fun n => {e (g n)})
    refine ⟨_,mem_image_of_mem _ m,b.mono fun n l => ?_⟩
    have le : r (e (g n)) ≤ p f n := Finset.le_sup (f := r)
      (l (Finset.mem_singleton_self _))
    exact (Function.leftInverse_invFun e.injective _).symm.trans_le le
  exact hit.lower.trans mk_image_le

end InfinitaryCombinatorics.TBE.PsiSpace.Stars
