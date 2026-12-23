import Formalizations.UniversalNull.GuardTags
import Formalizations.UniversalNull.TagEnumeration

/-! Any fixed array of disjoint blocks of tags of size greater than the
ground continuum names a set of positive Haar outer measure. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Ω : Type u} [LinearOrder Ω]
variable {p q : Prep s Ω} {v : p.Q} {B : Completion (Joint s Ω)}
variable {Q R : Type u} [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra R]

def PositiveArray (M : Type*) [CompleteBooleanAlgebra M] (J : Type*) :=
  ∃ f : J → ℕ → M, ∀ (X : RealFamily M) (v : M),
    (∀ j, v ≤ X.val (f j)) → X.NullAt (WindowBound.constant M cantorHaar) v → v = ⊥

theorem PositiveArray.rename {M : Type*} {N : Type*} [CompleteBooleanAlgebra M]
    [CompleteBooleanAlgebra N] (h : PositiveArray M I) (e : M ≃o N) :
    PositiveArray N I := by
  obtain ⟨f,g⟩ := h
  refine ⟨fun j => e ∘ f j,fun X v a k => ?_⟩
  apply e.symm.injective
  rw [BotHomClass.map_bot]
  exact g (X.rename e.symm) (e.symm v) (fun j => e.symm.monotone (a j))
    (RealFamily.rename_haar e.symm k)

theorem positive_array [WellFoundedLT Ω] [Nonempty Ω] [NoMaxOrder Ω] (s : CutLaw) (room : Room Ω) (e : (I × ℕ) ↪ Ω) (large : 𝔠 < #I) :
    PositiveArray (Completion (Joint s Ω)) I := by
  refine ⟨fun j n => tagValue s (e (j,n)),?_⟩
  intro X b all null
  by_contra pos
  obtain ⟨p,v,k,t⟩ := Prep.read_positive room pos
  obtain ⟨H,r,c⟩ := null
  obtain ⟨q,j,L,d⟩ := Prep.read_bounded room H p
  have fixed : L.bound = WindowBound.constant q.Q cantorHaar := by
    have m := d.2
    rw [r] at m
    apply WindowBound.unique
    intro i W
    apply (m i W).unique
    by_cases g : cantorHaar (W : Set Bits) ≤ budget i
    · simp only [WindowBound.constant,if_pos g]; exact q.read_top
    simp only [WindowBound.constant,if_neg g]; exact q.read_bot
  obtain ⟨i,free⟩ := vacant_word e large q
  let f : ℕ ↪ Ω := ⟨fun n => e (i,n),fun _ _ g => (Prod.mk.inj (e.injective g)).2⟩
  obtain ⟨z,l,a,w,out⟩ := q.random_word room cantorHaar f free L fixed
  have m := (d.1.up l).member w
  have n := (t.up (l.trans j)).mono m ((le_inf le_rfl (all i)).trans (c _))
  exact (Prep.up (l.trans j)).pos_map k (bot_unique (n.trans_eq out))

abbrev GuardIndex := PCF.Point (Order.succ (𝔠 : Cardinal.{0}))

theorem guard_count : #GuardIndex = Order.succ 𝔠 := mk_ord_toType _

theorem set_positive_array : PositiveArray SetAlgebra GuardIndex := by
  have k : Order.succ (𝔠 : Cardinal.{0}) ≤ #SetOrder :=
    (Order.succ_le_of_lt (small_wide fairLaw).large).trans (Order.cof_le_cardinalMk _)
  have l := (Order.le_succ (𝔠 : Cardinal.{0})).trans k
  have v : #(GuardIndex × ℕ) ≤ #SetOrder := bounded_prod l (guard_count.trans_le k)
    (mk_nat.trans_le (aleph0_le_continuum.trans l))
  obtain ⟨e⟩ := (show Nonempty ((GuardIndex × ℕ) ↪ SetOrder) from v)
  exact (positive_array fairLaw (room_of_cof (small_wide fairLaw).large) e
    ((Order.lt_succ _).trans_eq guard_count.symm)).rename (codedCompletion fairLaw SetOrder)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
