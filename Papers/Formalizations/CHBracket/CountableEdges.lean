import Formalizations.CHBracket.CountableGeneric

/-!
# Reading true membership through an actual child

For each pair of names we use one dense set. When membership is true
in the quotient we can follow a child that is still in our countable
family and whose Boolean weight is a retained condition.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey

open InfinitaryCombinatorics.Forcing.Boolean

variable {A : Type} [CompleteBooleanAlgebra A] {W : Type 1}

def decideEdge (x y : Name A) : Set A :=
  {b | b ≤ (Name.mem x y)ᶜ ∨ ∃ i, b ≤ y.weight i ⊓ Name.eqv x (y.child i)}

theorem edge_dense (x y : Name A) : DenseIn (decideEdge x y) := by
  intro b nz
  by_cases h : b ≤ (Name.mem x y)ᶜ
  · exact ⟨b,nz,le_rfl,.inl h⟩
  rw [le_compl_iff_disjoint_right,disjoint_iff,Name.mem,inf_iSup_eq,iSup_eq_bot] at h
  obtain ⟨i,t⟩ := not_forall.mp h
  exact ⟨_,t,inf_le_left,.inr ⟨i,inf_le_right⟩⟩

def Follows (S : Set (Name A)) (C : Set A) (U : Point A) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, U.model.mem (U.proj x) (U.proj y) →
    ∃ i, y.child i ∈ S ∧ y.weight i ∈ C ∧ U.holds (y.weight i) ∧ U.proj x = U.proj (y.child i)

variable (e : Name A ↪ W) (j : A ↪ W) (d : Set A ↪ W)

theorem choose_edge (x y : Name A) (b : A) :
    ∀ᶠ s in clubs W, b ∈ decideEdge x y → b ≤ (Name.mem x y)ᶜ ∨
      ∃ i, e (y.child i) ∈ s ∧ j (y.weight i) ∈ s ∧ b ≤ y.weight i ⊓ Name.eqv x (y.child i) := by
  apply clubs.given
  rintro (h|⟨i,h⟩)
  · exact Eventually.of_forall fun _ => .inl h
  filter_upwards [clubs.has (e (y.child i)),clubs.has (j (y.weight i))] with _ a c
  exact .inr ⟨i,a,c,h⟩

include e j d in
theorem follows :
    ∀ᶠ s in clubs W, ∀ U, Generic (j ⁻¹' s) (d ⁻¹' s) U → Follows (e ⁻¹' s) (j ⁻¹' s) U := by
  have a := clubs.each e fun x => clubs.each e fun y =>
    (clubs.has (d (decideEdge x y))).and (clubs.each j (choose_edge e j x y))
  filter_upwards [a] with s k U g x hx y hy p
  obtain ⟨r,t⟩ := k x hx y hy
  obtain ⟨b,hb,w,q⟩ := g _ r (edge_dense x y)
  rcases t b hb q with h|⟨i,m,n,h⟩
  · exact ((U.compl _).mp (U.mono w h) ((U.mem _ _).mp p)).elim
  obtain ⟨c,l⟩ := (U.inf _ _).mp (U.mono w h)
  exact ⟨i,m,n,c,(U.eq _ _).mpr l⟩

theorem Follows.wellFounded {S : Set (Name A)} {C : Set A} {U : Point A}
    (f : Follows S C U) :
    WellFounded (fun x y : S => U.model.mem (U.proj x) (U.proj y)) := by
  let r := fun x y : S => U.model.mem (U.proj x) (U.proj y)
  have a (y : Name A) : y ∈ S → ∀ z : S, U.proj z = U.proj y → Acc r z := by
    induction y with
    | mk I u b ih =>
      intro hy z h
      apply Acc.intro
      intro x t
      change U.model.mem (U.proj x) (U.proj z) at t
      rw [h] at t
      obtain ⟨i,m,_,_,v⟩ := f x x.property _ hy t
      exact ih i m x v
  exact ⟨fun y => a _ y.property y rfl⟩

def extension {S : Set (Name A)} {C : Set A} {U : Point A}
    (small : S.Countable) (inh : S.Nonempty) (closed : Stable (names A) S)
    (edge : Follows S C U) : Fragment U.model :=
  restrict U.proj U.extensional (names_correct U) small inh closed edge.wellFounded

theorem countable_extension {a : A} (nz : a ≠ ⊥) :
    ∃ U : Point A, U.holds a ∧ Nonempty (Fragment U.model) := by
  let X := Name A ⊕ A ⊕ Set A
  let i : Name A ↪ X := .inl
  let j : A ↪ X := Function.Embedding.inl.trans .inr
  let d : Set A ↪ X := Function.Embedding.inr.trans .inr
  let x : Name A := Classical.choice inferInstance
  obtain ⟨s,c,p,h,q,U,t,g⟩ := (clubs.small.and ((clubs.has (i x)).and
    ((stable (names A) i).and ((follows i j d).and (generic j d a nz))))).exists
  exact ⟨U,t,⟨extension (c.preimage i.injective) ⟨x,p⟩ h (q U g)⟩⟩

theorem transitive_of_forced {T : YesMetaZFC.SetTheory.Theory} {a : A} (nz : a ≠ ⊥)
    (h : ∀ φ, T φ → a ≤ sentence A φ) : ∃ N : TransitiveModel, N.model.Models T := by
  obtain ⟨U,p,⟨F⟩⟩ := countable_extension nz
  exact ⟨F.result,F.models ⟨U.extensional,fun φ t => (U.sentence_iff φ).mpr (U.mono p (h φ t))⟩⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
