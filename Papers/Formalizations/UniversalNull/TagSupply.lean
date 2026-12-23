import Formalizations.UniversalNull.TagBook

/-! Merge compatible tag assignments and put names for every
remaining top element strictly above all old positions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

variable {Ω : Type u} [LinearOrder Ω]

theorem small_union {X : Type u} {S T : Set X} (a : #S ≤ 𝔠) (b : #T ≤ 𝔠) :
    #(S ∪ T : Set X) ≤ 𝔠 :=
  (mk_union_le _ _).trans ((add_le_add a b).trans_eq (Cardinal.add_eq_self aleph0_le_continuum))

theorem small_iUnion {X : Type u} {S : I → Set X} (a : #I ≤ 𝔠) (b : ∀ i, #(S i) ≤ 𝔠) :
    #(⋃ i, S i) ≤ 𝔠 :=
  (mk_iUnion_le S).trans ((mul_le_mul' a (ciSup_le' b)).trans_eq
    (Cardinal.mul_eq_self aleph0_le_continuum))

def Room (Ω : Type u) [LinearOrder Ω] : Prop :=
  ∀ (S : Set Ω), #S ≤ 𝔠 → ∀ (X : Type u), #X ≤ 𝔠 →
    ∃ f : X ↪ Ω, ∀ t ∈ S, ∀ x, t < f x

def TagBook.merge (b c : TagBook Ω Q) : TagBook Ω Q := by
  classical
  exact ⟨b.dom ∪ c.dom,fun t => if t ∈ b.dom then b.val t else c.val t,
    small_union b.small c.small⟩

variable {a : I → Ω} {b c : TagBook Ω Q}

theorem TagBook.merge_left (b c : TagBook Ω Q) :
    b.Maps (b.merge c) (Endpoint.ident _) := by
  classical
  exact fun i k => ⟨Or.inl k,if_pos k⟩

theorem TagBook.merge_right (h : ∀ t ∈ b.dom, t ∈ c.dom → b.val t = c.val t) :
    c.Maps (b.merge c) (Endpoint.ident _) := by
  classical
  intro i k
  refine ⟨Or.inr k,?_⟩
  by_cases p : i ∈ b.dom
  · exact (if_pos p).trans (h i p k)
  exact if_neg p

theorem TagBook.Sound.merge (h : b.Sound D a) (k : c.Sound D a) :
    (b.merge c).Sound D a := by
  classical
  intro t l i p m
  change (if t ∈ b.dom then b.val t else c.val t) ∈ _
  split_ifs with e
  · exact h t e i p m
  exact k t ((show t ∈ b.dom ∨ t ∈ c.dom from l).resolve_left e) i p m

theorem TagBook.Sound.fill (h : b.Sound D a) (r : Room Ω)
    (k : #I ≤ 𝔠) (t : #Q ≤ 𝔠) :
    ∃ d : TagBook Ω Q, d.Full ∧ d.Sound D a ∧ b.Maps d (Endpoint.ident _) := by
  obtain ⟨f,m⟩ := r (b.dom ∪ range a) (small_union b.small (mk_range_le.trans k)) Q t
  let c : TagBook Ω Q := ⟨range f,Function.invFun f,mk_range_le.trans t⟩
  have hc : c.Sound D a := by
    rintro _ ⟨x,rfl⟩ i p l
    exact (m _ (Or.inr (mem_range_self i)) x).not_gt l |>.elim
  have e : c.Maps (b.merge c) (Endpoint.ident _) := by
    apply TagBook.merge_right
    rintro _ p ⟨x,rfl⟩
    exact (lt_irrefl _ (m _ (Or.inl p) x)).elim
  refine ⟨_,?_,h.merge hc,b.merge_left c⟩
  intro x
  obtain ⟨a,p⟩ := e (f x) (mem_range_self x)
  exact ⟨_,a,p.trans (Function.leftInverse_invFun f.injective x)⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
