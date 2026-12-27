import Formalizations.CHBracket.OrdinaryNames

/-!
# The hereditary name predicate and the name for the generic filter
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


theorem ordinary_isName (h : OrderClosed G A) (x : Name A) (m : ordinary x ∈ G.X) :
    IsName h.P (G.col ⟨_,m⟩) := by
  induction x with
  | mk I f w ih =>
    let x := Name.mk I f w
    have step {z : 𝕍} (k : z ∈ G.col ⟨_,m⟩) :
        ∃ (i : I) (t : ordinary (f i) ∈ G.X) (a : w i ∈ conditions G A),
          w i ≠ ⊥ ∧ z = ZFSet.pair (G.col ⟨_,t⟩) (point ⟨_,a⟩) := by
      obtain ⟨⟨b,u⟩,p,rfl⟩ := (G.child _ _).mp k
      obtain ⟨i,n,e⟩ := (ordinary_iff x b).mp p
      subst b
      obtain ⟨t,a⟩ := h.pair.parts _ _ u
      exact ⟨i,t,a,n,Ground.pair_eq h.pair ⟨_,t⟩ ⟨_,a⟩⟩
    constructor
    · intro z k
      obtain ⟨i,t,a,n,rfl⟩ := step k
      exact ⟨_,_,(h.point_mem ⟨_,a⟩).mpr n,rfl⟩
    intro y p k
    obtain ⟨i,t,a,n,e⟩ := step k
    rw [(ZFSet.pair_inj.mp e).1]
    exact ih i t

def dot (A : Type) [CompleteBooleanAlgebra A] : Name A :=
  .mk A (fun a => checked A (labels A a)) id

theorem generic_value (E : Evaluation G A) (c : E.C = conditions G A) (p : dot A ∈ E.S) :
    E.val ⟨_,p⟩ = filterSet G E.U := by
  apply ZFSet.ext
  intro z
  rw [E.edge_mem,filter_iff]
  constructor
  · rintro ⟨a,m,k,u,rfl⟩
    let x : conditions G A := ⟨a,c ▸ k⟩
    exact ⟨x,u,(E.check_val (marked x)).symm⟩
  rintro ⟨x,t,rfl⟩
  exact ⟨x.val,E.check _ x.property,c.symm ▸ x.property,t,E.check_val (marked x)⟩

def Origin (x : 𝕍) (a : A) (y : Name A) (z : 𝕍) :=
  ZFSet.pair z (labels A a) ∈ x ∧ tree A z = y

structure Linked (E : Evaluation G A) : Prop where
  order : OrderClosed G A
  conditions : E.C = SetForcing.conditions G A
  generic : Generic (SetForcing.conditions G A) (labelSets A ⁻¹' G.X) E.U
  dot : SetForcing.dot A ∈ E.S
  names : ∀ x ∈ E.S, ordinary x ∈ G.X
  trees : ∀ x ∈ G.X, tree A x ∈ E.S
  pick : ∀ x ∈ G.X, ∀ a ∈ SetForcing.conditions G A, ∀ y ∈ E.S,
    (∃ z, Origin x a y z) → ∃ z ∈ G.X, Origin x a y z

theorem linked {W : Type 1} (i : 𝕍 ↪ W) (e : Name A ↪ W) (a : A) (nz : a ≠ ⊥) :
    ∀ᶠ s in clubs W, ∀ G : Ground, G.X = i ⁻¹' s →
      ∃ E : Evaluation G A, E.U.holds a ∧ Linked E := by
  have p := clubs.each e fun x => clubs.has (i (ordinary x))
  have t := clubs.each i fun x => clubs.has (e (tree A x))
  have b := clubs.each i fun x => clubs.each ((labels A).trans i) fun a =>
    clubs.each e fun y => clubs.has (i (Classical.epsilon (Origin x a y)))
  filter_upwards [p,t,clubs.has (e (dot A)),order_closed i A,choose i e a nz,b]
    with s k r u l j q G eq
  obtain ⟨E,es,c,m,g⟩ := j G eq
  refine ⟨E,m,l G eq,c,by rw [c] at g;exact g,?_,?_,?_,?_⟩
  · rw [es];exact u
  · rw [es,eq];exact k
  · rw [es,eq];exact r
  · unfold conditions
    rw [es,eq]
    exact fun x hx a ha y hy t => ⟨_,q x hx a ha y hy,Classical.epsilon_spec t⟩

end SetForcing
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
