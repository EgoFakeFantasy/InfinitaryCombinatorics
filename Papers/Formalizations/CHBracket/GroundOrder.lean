import Formalizations.CHBracket.GroundPairs

/-!
# Coding the positive cone of an ambient Boolean algebra

A retained condition is represented by the collapse of its ordinal
label. The relation in the ground is exactly the restricted order.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey
open InfinitaryCombinatorics.Forcing.Boolean
namespace SetForcing
variable {A : Type} [CompleteBooleanAlgebra A] {G : Ground}

def carrier (A : Type) [CompleteBooleanAlgebra A] : 𝕍 := labelSet {a : A | a ≠ ⊥}

def order (A : Type) [CompleteBooleanAlgebra A] : 𝕍 :=
  ZFSet.range fun w : {p : A × A // p.1 ≠ ⊥ ∧ p.1 ≤ p.2} =>
    ZFSet.pair (labels A w.val.1) (labels A w.val.2)

def conditions (G : Ground) (A : Type) := labels A ⁻¹' G.X

def marked (x : conditions G A) : G.X := ⟨_,x.property⟩
def point (x : conditions G A) : 𝕍 := G.col (marked x)

omit [CompleteBooleanAlgebra A] in
theorem point_inj : Function.Injective (point (G := G) (A := A)) :=
  fun _ _ e => Subtype.ext ((labels A).injective (congrArg Subtype.val (G.inj e)))

def trace (A : Type) (d : 𝕍) : Set A := {a | labels A a ∈ d}

structure OrderClosed (G : Ground) (A : Type) [CompleteBooleanAlgebra A] : Prop where
  pair : PairClosed G.X
  dom : carrier A ∈ G.X
  rel : order A ∈ G.X
  top : (⊤ : A) ∈ conditions G A
  inf : ∀ x ∈ conditions G A, ∀ y ∈ conditions G A, x ⊓ y ∈ conditions G A
  trace : ∀ d ∈ G.X, labelSet (SetForcing.trace A d) ∈ G.X
  reflect : ∀ d ∈ G.X, DenseBelow (conditions G A) (SetForcing.trace A d) →
    DenseIn (SetForcing.trace A d)

theorem reflect {W : Type 1} (i : 𝕍 ↪ W) (A : Type) [CompleteBooleanAlgebra A] (d : 𝕍) :
    ∀ᶠ s in clubs W, DenseBelow (labels A ⁻¹' (i ⁻¹' s)) (trace A d) → DenseIn (trace A d) := by
  by_cases h : DenseIn (trace A d)
  · exact Eventually.of_forall fun _ _ => h
  unfold DenseIn at h
  obtain ⟨b,t⟩ := not_forall.mp h
  filter_upwards [clubs.has (i (labels A b))] with s k m
  exfalso
  apply t
  intro nz
  obtain ⟨c,_,v,p,q⟩ := m b k nz
  exact ⟨c,v,p,q⟩

theorem order_closed {W : Type 1} (i : 𝕍 ↪ W) (A : Type) [CompleteBooleanAlgebra A] :
    ∀ᶠ s in clubs W, ∀ G : Ground, G.X = i ⁻¹' s → OrderClosed G A := by
  let j := (labels A).trans i
  have a := clubs.each j fun x => clubs.each j fun y => clubs.has (j (x ⊓ y))
  have t := clubs.each i fun d => (clubs.has (i (labelSet (trace A d)))).and (reflect i A d)
  filter_upwards [pair_closed i,clubs.has (i (carrier A)),clubs.has (i (order A)),
    clubs.has (j ⊤),a,t] with s p d r u k h G e
  constructor
  · rwa [e]
  · rw [e];exact d
  · rw [e];exact r
  · unfold conditions;rw [e];exact u
  · unfold conditions;rw [e];exact k
  · rw [e];exact fun d hd => (h d hd).1
  · unfold conditions;rw [e];exact fun d hd => (h d hd).2

namespace OrderClosed
variable (h : OrderClosed G A)

def P := G.col ⟨_,h.dom⟩
def R := G.col ⟨_,h.rel⟩

theorem point_mem (x : conditions G A) : point x ∈ h.P ↔ x.val ≠ ⊥ :=
  (G.mem (marked x) ⟨_,h.dom⟩).trans (label_mem {a | a ≠ ⊥} x.val)

theorem mem_P (z : 𝕍) : z ∈ h.P ↔ ∃ x : conditions G A, x.val ≠ ⊥ ∧ point x = z := by
  constructor
  · intro hz
    obtain ⟨⟨t,ht⟩,k,rfl⟩ := (G.child ⟨_,h.dom⟩ _).mp hz
    obtain ⟨a,r⟩ := ZFSet.mem_range.mp k
    change labels A a.val = t at r
    subst t
    exact ⟨⟨a.val,ht⟩,a.property,rfl⟩
  rintro ⟨x,m,rfl⟩
  exact (h.point_mem x).mpr m

theorem mem_R (z : 𝕍) : z ∈ h.R ↔
    ∃ x y : conditions G A, x.val ≠ ⊥ ∧ x.val ≤ y.val ∧ z = ZFSet.pair (point x) (point y) := by
  constructor
  · intro hz
    obtain ⟨⟨t,ht⟩,k,rfl⟩ := (G.child ⟨_,h.rel⟩ _).mp hz
    obtain ⟨a,r⟩ := ZFSet.mem_range.mp k
    change ZFSet.pair (labels A a.val.1) (labels A a.val.2) = t at r
    subst t
    obtain ⟨u,v⟩ := h.pair.parts _ _ ht
    exact ⟨⟨_,u⟩,⟨_,v⟩,a.property.1,a.property.2,Ground.pair_eq h.pair ⟨_,u⟩ ⟨_,v⟩⟩
  rintro ⟨x,y,m,r,rfl⟩
  exact (Ground.pair_mem h.pair (marked x) (marked y) ⟨_,h.rel⟩).mpr
    (ZFSet.mem_range.mpr ⟨⟨(x,y),m,r⟩,rfl⟩)

theorem reads (x y : 𝕍) : ZFSet.pair x y ∈ h.R ↔
    ∃ a b : conditions G A, a.val ≠ ⊥ ∧ a.val ≤ b.val ∧ x = point a ∧ y = point b := by
  simp only [h.mem_R,ZFSet.pair_inj]

theorem entry (x y : conditions G A) (a : x.val ≠ ⊥) (l : x.val ≤ y.val) :
    ZFSet.pair (point x) (point y) ∈ h.R := (h.reads _ _).mpr ⟨_,_,a,l,rfl,rfl⟩

end OrderClosed
end SetForcing
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
