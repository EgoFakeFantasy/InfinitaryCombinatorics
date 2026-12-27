import Formalizations.CHBracket.CountablePosets

/-!
# Reading Kuratowski pairs through the countable collapse
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey

structure PairClosed (s : Set 𝕍) : Prop where
  single : ∀ x ∈ s, ({x} : 𝕍) ∈ s
  double : ∀ x ∈ s, ∀ y ∈ s, ({x,y} : 𝕍) ∈ s
  parts : ∀ x y, ZFSet.pair x y ∈ s → x ∈ s ∧ y ∈ s

theorem pair_closed {W : Type 1} (i : 𝕍 ↪ W) : ∀ᶠ s in clubs W, PairClosed (i ⁻¹' s) := by
  have a := clubs.each i fun x => clubs.has (i {x})
  have b := clubs.each i fun x => clubs.each i fun y => clubs.has (i {x,y})
  have t : ∀ᶠ s in clubs W, ∀ z, i z ∈ s →
      ∀ x y, z = ZFSet.pair x y → i x ∈ s ∧ i y ∈ s := by
    apply clubs.each i
    intro z
    by_cases h : ∃ x y, z = ZFSet.pair x y
    · obtain ⟨x,y,rfl⟩ := h
      filter_upwards [clubs.has (i x),clubs.has (i y)] with _ u v x' y' e
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      exact ⟨u,v⟩
    exact Eventually.of_forall fun _ x y e => (h ⟨x,y,e⟩).elim
  filter_upwards [a,b,t] with _ u v k
  exact ⟨u,v,fun x y m => k _ m x y rfl⟩

namespace Ground
variable {G : Ground} (h : PairClosed G.X)

def pair (x y : G.X) : G.X :=
  ⟨ZFSet.pair x.val y.val,h.double _ (h.single _ x.property)
    _ (h.double _ x.property _ y.property)⟩

theorem one (x : G.X) : G.col ⟨_,h.single _ x.property⟩ = {G.col x} := by
  apply ZFSet.ext
  intro z
  rw [G.child,ZFSet.mem_singleton]
  constructor
  · rintro ⟨y,t,rfl⟩
    exact congrArg G.col (Subtype.ext (ZFSet.mem_singleton.mp t))
  rintro rfl
  exact ⟨x,ZFSet.mem_singleton.mpr rfl,rfl⟩

theorem two (x y : G.X) :
    G.col ⟨_,h.double _ x.property _ y.property⟩ = {G.col x,G.col y} := by
  apply ZFSet.ext
  intro z
  rw [G.child,ZFSet.mem_pair]
  constructor
  · rintro ⟨w,t,rfl⟩
    exact (ZFSet.mem_pair.mp t).imp (fun e => congrArg G.col (Subtype.ext e))
      (fun e => congrArg G.col (Subtype.ext e))
  rintro (rfl|rfl)
  · exact ⟨x,ZFSet.mem_pair.mpr (.inl rfl),rfl⟩
  exact ⟨y,ZFSet.mem_pair.mpr (.inr rfl),rfl⟩

theorem pair_eq (x y : G.X) :
    G.col (pair h x y) = ZFSet.pair (G.col x) (G.col y) := by
  exact (two h ⟨_,h.single _ x.property⟩ ⟨_,h.double _ x.property _ y.property⟩).trans
    (by rw [one h,two h];rfl)

include h in
theorem pair_mem (x y z : G.X) :
    ZFSet.pair (G.col x) (G.col y) ∈ G.col z ↔ ZFSet.pair x.val y.val ∈ z.val := by
  rw [← pair_eq h]
  exact G.mem _ _

include h in
theorem read_pair (z : G.X) {x y : 𝕍} (m : ZFSet.pair x y ∈ G.col z) :
    ∃ a b : G.X, ZFSet.pair a.val b.val ∈ z.val ∧ G.col a = x ∧ G.col b = y := by
  obtain ⟨c,k,e⟩ := (G.child _ _).mp m
  have q : ZFSet.pair x y ∈ G.result.V :=
    e ▸ (show G.col c ∈ G.result.V from (G.part.val c).property)
  have descend (w : 𝕍) (p : w ∈ (ZFSet.pair x y).sUnion) : ∃ a : G.X, G.col a = w := by
    obtain ⟨u,r,s⟩ := ZFSet.mem_sUnion.mp p
    have := G.small.to_subtype
    exact ZFSet.mem_range.mp (G.result.trans _ (G.result.trans _ q r) s)
  have a : ({x,y} : 𝕍) ∈ ZFSet.pair x y := ZFSet.mem_pair.mpr (.inr rfl)
  obtain ⟨u,rfl⟩ := descend x (ZFSet.mem_sUnion.mpr ⟨_,a,ZFSet.mem_pair.mpr (.inl rfl)⟩)
  obtain ⟨v,rfl⟩ := descend y (ZFSet.mem_sUnion.mpr ⟨_,a,ZFSet.mem_pair.mpr (.inr rfl)⟩)
  exact ⟨u,v,(pair_mem h _ _ _).mp m,rfl,rfl⟩

end Ground
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
