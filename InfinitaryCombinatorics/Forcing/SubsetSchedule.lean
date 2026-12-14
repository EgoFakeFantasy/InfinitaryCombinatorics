import InfinitaryCombinatorics.Forcing.LocalComparison
import InfinitaryCombinatorics.Forcing.SmallSplitting

/-! Scheduling local representatives. Maximality is tested below
each positive Boolean value, so the full space of names may be larger
than the ordinal used for the recursion. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal

variable {B : Type} [CompleteBooleanAlgebra B] {κ : Cardinal.{0}}
  {D : (ℕ → B) → Prop}

def SubsetSchedule (D : (ℕ → B) → Prop) (κ : Cardinal.{0}) :=
  ∃ f : κ.ord.ToType → ℕ → B, (∀ i, D (f i)) ∧
    ∀ x, D x → ∀ p : B, p ≠ ⊥ → ∃ q ≤ p, q ≠ ⊥ ∧ ∃ i, ∀ n, AgreeOn q (x n) (f i n)

theorem SubsetSchedule.of_global (cnt : #(ℕ → B) ≤ κ) (ne : ∃ v, D v) :
    SubsetSchedule D κ := by
  classical
  let T := {v : ℕ → B | D v}
  haveI : Nonempty T := Set.nonempty_coe_sort.mpr ne
  obtain ⟨e⟩ := (show Nonempty (T ↪ κ.ord.ToType) from
    ((mk_set_le _).trans cnt).trans_eq (mk_ord_toType _).symm)
  refine ⟨fun i => (Function.invFun e i).val,fun i => (Function.invFun e i).property,
    fun v hv p hp => ⟨p,le_rfl,hp,?_⟩⟩
  obtain ⟨i,eq⟩ := Function.invFun_surjective e.injective (⟨v,hv⟩ : T)
  exact ⟨i,fun n => by
    change AgreeOn p (v n) ((Function.invFun e i).val n)
    rw [eq]
    rfl⟩

theorem LocalCover.schedule {P : Type} [Preorder P] [Nonempty P]
    {E : (ℕ → Completion P) → Prop}
    (h : LocalCover (fun x : ℕ → Completion P => x) E κ) (ne : ∃ v, E v) :
    SubsetSchedule E κ := by
  classical
  obtain ⟨F,size,valid,read⟩ := h
  obtain ⟨v,hv⟩ := ne
  obtain ⟨_,_,y,hy,_⟩ := read v hv (Classical.arbitrary P)
  haveI : Nonempty F := ⟨⟨y,hy⟩⟩
  obtain ⟨e⟩ := (show Nonempty (F ↪ κ.ord.ToType) from size.trans_eq (mk_ord_toType _).symm)
  refine ⟨fun i => (Function.invFun e i).val,
    fun i => valid _ (Function.invFun e i).property,fun x hx b nz => ?_⟩
  obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 b nz
  obtain ⟨q,qp,w,hw,a⟩ := read x hx p
  obtain ⟨i,eq⟩ := Function.invFun_surjective e.injective (⟨w,hw⟩ : F)
  exact ⟨cone q,(cone_mono qp).trans l,cone_pos q,i,fun n => by
    change AgreeOn (cone q) (x n) ((Function.invFun e i).val n)
    rw [eq]
    exact a n⟩

theorem schedule_test {f : κ.ord.ToType → ℕ → B}
    (read : ∀ x, D x → ∀ p : B, p ≠ ⊥ → ∃ q ≤ p, q ≠ ⊥ ∧ ∃ i, ∀ n, AgreeOn q (x n) (f i n))
    (test : (ℕ → B) → B)
    (loc : ∀ p (x y : ℕ → B), (∀ n, AgreeOn p (x n) (y n)) → AgreeOn p (test x) (test y))
    (x : ℕ → B) (hx : D x) (zero : ∀ i, test (f i) = ⊥) : test x = ⊥ := by
  by_contra pos
  obtain ⟨q,l,nz,i,h⟩ := read x hx (test x) pos
  have eq := loc q x (f i) h
  unfold AgreeOn at eq
  rw [inf_eq_left.mpr l,zero,inf_bot_eq] at eq
  exact nz eq

end InfinitaryCombinatorics.Forcing
