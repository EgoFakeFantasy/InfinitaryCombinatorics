import InfinitaryCombinatorics.Forcing.MadNames
import InfinitaryCombinatorics.Forcing.UltraGround
import InfinitaryCombinatorics.Invariants.Classical

/-! The two-valued calculation recovers the native almost disjointness
number, including the exclusion of finite maximal partitions. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal MADTheory
universe u

variable {B : Type} [CompleteBooleanAlgebra B] {κ μ : Cardinal}

theorem MADValue.unique [Nontrivial B] (h : MADValue B κ) (g : MADValue B μ) :
    κ = μ := by
  have le {a b : Cardinal} (u : MADValue B a) (l : MADValue B b) : b ≤ a := by
    by_contra! lt
    obtain ⟨⟨J,f,inf,size,ad,maximal⟩,_⟩ := u
    obtain ⟨v,hv,miss⟩ := l.2 J inf (size.trans_lt lt) f ad
    have full : (⨅ j, (infiniteValue (v ⊓ f j))ᶜ) = ⊤ :=
      top_unique (le_iInf fun j => by rw [miss j,compl_bot])
    exact top_ne_bot (full.symm.trans (maximal _ hv))
  exact le_antisymm (le g h) (le h g)

theorem prop_finite (s : Set ℕ) : infiniteValue (B := Prop) s.Mem = ⊥ ↔ s.Finite := by
  have e := (infiniteValue_iff (B := Prop) (v := s.Mem)).trans prop_infinite
  simp only [Prop.top_eq_true,eq_iff_iff,iff_true] at e
  simp only [Prop.bot_eq_false,eq_iff_iff,iff_false,e,not_infinite]

theorem prop_mad : MADValue Prop κ ↔ κ = almostDisjointnessNumber := by
  have exactValue : MADValue Prop almostDisjointnessNumber := by
    obtain ⟨A,hA,size⟩ := exists_minimum_mad_nat
    refine ⟨⟨A,fun a => a.val.Mem,infinite_coe_iff.mpr hA.1.1,size.le,?_,?_⟩,?_⟩
    · simpa only [prop_check] using (ground_ad (B := Prop) hA.1.2)
    · intro v hv
      obtain ⟨a,ha,hit⟩ := hA.2 {n | v n} ((prop_infinite (s := {n | v n})).mp hv)
      have eq := infiniteValue_iff.mpr (prop_infinite.mpr hit)
      refine bot_unique (iInf_le_of_le (⟨a,ha⟩ : A) ?_)
      exact (congrArg (fun x : Prop => xᶜ) eq).le.trans compl_top.le
    intro J inf small f h
    let g (i : J) := {n | f i n}
    have fin (i j) (ne : i ≠ j) : (g i ∩ g j).Finite :=
      (prop_finite (g i ∩ g j)).mp (h.2 i j ne)
    have inj : Function.Injective g := by
      intro i j eq
      by_contra ne
      exact ((prop_infinite (s := g j)).mp (h.1 j)) (by simpa [eq] using fin i j ne)
    by_contra no
    apply small.not_ge
    refine (almostDisjointnessNumber_le (M := range g) ?_).trans mk_range_le
    refine ⟨⟨infinite_range_of_injective inj,?_,?_⟩,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact (prop_infinite (s := g i)).mp (h.1 i)
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
      exact fin i j (fun e => ne (congrArg g e))
    intro s hs
    by_contra miss
    exact no ⟨s.Mem,prop_infinite.mpr hs,fun j => (prop_finite (s ∩ g j)).mpr
      (not_infinite.mp fun hit => miss ⟨_,mem_range_self j,hit⟩)⟩
  exact ⟨fun h => h.unique exactValue,fun e => e.symm ▸ exactValue⟩


end InfinitaryCombinatorics.Forcing
