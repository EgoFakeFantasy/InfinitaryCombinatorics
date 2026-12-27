import Formalizations.CHBracket.PowerEvaluation

/-!
# Indexed graphs in a transitive model without power set

The indexing here is external. Only the domain and the defining
parameters need to be in the model. Collection bounds the range,
then separation takes the graph.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}


namespace World
variable {W : World} {A : Z} {I : Type} {n : ℕ}

theorem indexed (a : A ∈ W.U) {x : I → Z} (span : ∀ z, z ∈ A ↔ ∃ i, x i = z)
    (p : Test (n+2)) (ρ : Fin n → Z) (h : ∀ t, ρ t ∈ W.U)
    (f : I → Z) (m : ∀ i, f i ∈ W.U)
    (calcAt : ∀ i, ∀ y ∈ W.U, p.eval W (Fin.cons y (Fin.cons (x i) ρ)) ↔ f i = y) :
    ZFSet.range (fun i => (x i).pair (f i)) ∈ W.U := by
  have all : ∀ z ∈ A, ∃ y ∈ W.U, p.eval W (Fin.cons y (Fin.cons z ρ)) := by
    intro z hz
    obtain ⟨i,rfl⟩ := (span z).mp hz
    exact ⟨_,m i,(calcAt i _ (m i)).mpr rfl⟩
  obtain ⟨B,b,c⟩ := collect a p ρ h all
  refine relation a b p ρ h ?_
  intro z
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    have t := (span _).mpr ⟨i,rfl⟩
    obtain ⟨y,u,v⟩ := c _ t
    exact ⟨_,t,y,u,congrArg _ ((calcAt _ _ (down b u)).mp v),v⟩
  rintro ⟨z,t,y,u,rfl,v⟩
  obtain ⟨i,rfl⟩ := (span _).mp t
  exact ⟨i,congrArg _ ((calcAt _ _ (down b u)).mp v)⟩

theorem imageOf {x : I → Z}
    {f : I → Z} (g : ZFSet.range (fun i => (x i).pair (f i)) ∈ W.U)
    {Y : Z} (h : Y ∈ W.U) (v : Z) (e : ∀ z, z ∈ v ↔ ∃ i, x i ∈ Y ∧ f i = z) :
    v ∈ W.U := by
  let G := ZFSet.range fun i => (x i).pair (f i)
  refine cut (union (union g)) (.exIn 1 (.edge 3 0 1)) ![Y,G]
    (by intro i; fin_cases i <;> [exact h; exact g]) ?_
  intro z
  change z ∈ v ↔ z ∈ G.sUnion.sUnion ∧ ∃ t ∈ Y, t.pair z ∈ G
  rw [e]
  constructor
  · rintro ⟨i,m,rfl⟩
    have c : (x i).pair (f i) ∈ G := ZFSet.mem_range.mpr ⟨i,rfl⟩
    exact ⟨(projections c).2,_,m,c⟩
  rintro ⟨_,t,m,l⟩
  obtain ⟨i,u⟩ := ZFSet.mem_range.mp l
  obtain ⟨rfl,d⟩ := ZFSet.pair_inj.mp u
  exact ⟨i,m,d⟩

end World

namespace Elementary
variable {W V : World} (e : Elementary W V)

theorem functionValue {G x y : Z} (g : G ∈ W.U) (a : x ∈ W.U) (b : y ∈ W.U)
    (val : ∀ z ∈ W.U, x.pair z ∈ G ↔ y = z) {t : Z} (m : t ∈ V.U) :
    (e.j x).pair t ∈ e.j G ↔ e.j y = t :=
  (e.iff (.all (.equiv (.edge 3 2 0) (.eq 1 0))) ![y,x,G]
    (by intro i; fin_cases i <;> [exact b; exact a; exact g])).mp val t m

theorem ordered {x y : Z} (a : x ∈ W.U) (b : y ∈ W.U) :
    e.j (x.pair y) = (e.j x).pair (e.j y) :=
  (e.iff (.pair 0 1 2) ![x.pair y,x,y] (by
    intro i; fin_cases i <;> [exact W.pair a b; exact a; exact b])).mp rfl

end Elementary

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
