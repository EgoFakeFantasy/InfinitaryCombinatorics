import Formalizations.CHBracket.CountableTables

/-!
# Coordinate sets with jointly listed representatives

The set of indices itself need not be in the local model. Its members
only need to have representatives among the rows of a common table.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
open Cardinal
variable {κ : Cardinal.{0}}

namespace Hull
variable {M : Hull κ} {I : Type} {D E : Set M.W}

def Covered (D : Set M.W) : Prop :=
  ∃ F : Stage κ → Stage κ → Stage κ, M.Grid F ∧
    ∀ x ∈ D, ∃ k, F k =ᶠ[M.U] fun i => M.component i x

theorem Covered.mono (d : Covered D) (e : E ⊆ D) : Covered E := by
  obtain ⟨F,g,h⟩ := d
  exact ⟨F,g,fun _ x => h _ (e x)⟩

theorem Covered.rows (d : Covered D) (f : I → M.W) (a : ∀ i, f i ∈ D) :
    M.Represented (fun n j => M.component j (f n)) := by
  obtain ⟨F,g,h⟩ := d
  choose k hk using fun n => h (f n) (a n)
  exact ⟨_,g.listed.subst k,hk⟩

theorem Covered.of_rows {f : I → M.W}
    (h : M.Represented (fun n j => M.component j (f n))) : Covered (range f) := by
  obtain ⟨u,⟨d,F,g,e⟩,t⟩ := h
  refine ⟨F,g,?_⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨d i,by rw [e]; exact t i⟩

variable [OrderBot (Stage κ)] [M.Prepared]

theorem covered_diag : Covered (range M.diag) := by
  have e : M.Good id := (Prepared.stage _).mpr M.ident
  refine ⟨_,e.firstCol,?_⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨i,(M.proj_diag i).mono fun _ e => e.symm⟩

theorem covered_single (x : M.W) : Covered {x} := by
  refine ⟨_,(M.component_good x).secondCol,?_⟩
  rintro z h
  obtain rfl : z = x := h
  exact ⟨⊥,EventuallyEq.rfl⟩

variable [M.Arrays]

theorem covered_nat (D : ℕ → Set M.W) (h : ∀ n, Covered (D n)) :
    Covered (⋃ n, D n) := by
  unfold Covered at h
  choose F g e using h
  let T := ↥(⋃ n, D n)
  choose d hd using fun a : T => mem_iUnion.mp a.property
  choose k hk using fun a : T => e (d a) a.val (hd a)
  obtain ⟨u,⟨v,G,l,q⟩,w⟩ := Represented.combine g d k
  refine ⟨G,l,fun x hx => ?_⟩
  let a : T := ⟨x,hx⟩
  exact ⟨v a,by rw [q]; exact (w a).trans (hk a)⟩

theorem covered_union [Countable I] (D : I → Set M.W) (h : ∀ n, Covered (D n)) :
    Covered (⋃ n, D n) := by
  cases isEmpty_or_nonempty I with
  | inl v =>
    exact covered_diag.mono (by
      intro x hx
      obtain ⟨i,_⟩ := mem_iUnion.mp hx
      exact isEmptyElim i)
  | inr v =>
    obtain ⟨f,a⟩ := Countable.exists_injective_nat I
    have e := Function.leftInverse_invFun a
    refine (covered_nat (fun n => D (Function.invFun f n)) (fun _ => h _)).mono ?_
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨f i,by rw [e i]; exact hi⟩

theorem Covered.union (d : Covered D) (e : Covered E) : Covered (D ∪ E) := by
  let F := fun i : Bool => if i then D else E
  have h : ∀ i, Covered (F i) := by
    intro i
    cases i <;> assumption
  exact (covered_union F h).mono fun _ p => p.elim
    (fun a => mem_iUnion.mpr ⟨true,a⟩) (fun b => mem_iUnion.mpr ⟨false,b⟩)

theorem covered_countable (h : D.Countable) : Covered D := by
  let := h.to_subtype
  refine (covered_union (fun i : D => {i.val}) (fun i => covered_single i.val)).mono ?_
  exact fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,rfl⟩

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
