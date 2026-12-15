import InfinitaryCombinatorics.MAD.PsiStrongStars

/-!
# Finite-row tests

Tsaban, Theorems 2.1 and 2.2. In the special cover only isolated
points outside every row need their own singleton. This implements
the substitution for selected singletons before making any choices.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace.Stars

open Set Cardinal Invariants

abbrev Table (X : Type) := ℕ → Finset X

def Rows (d : Test) (A : Set (Set ℕ)) : Prop :=
  ∀ f : A → ℕ → ℕ, ∃ F : Table A, ∀ a, Hit d fun n =>
    ∃ b ∈ F n, (row f n a ∩ row f n b).Nonempty

variable {A : Set (Set ℕ)} {d : Test} {f : A → ℕ → ℕ} {n : ℕ}

theorem hood_injective (f : A → ℕ → ℕ) (n : ℕ) : Function.Injective (hood f n) := by
  intro a b e
  apply (point_hood (f := f) (n := n)).mp
  rw [← e]
  exact point_hood.mpr rfl

theorem row_witness (ha : ∀ a ∈ A, a.Infinite) {a : A}
    {V : Set (PsiSpace A)} (m : V ∈ canonical f n)
    (hit : (hood f n a ∩ V).Nonempty) :
    ∃ b, V = hood f n b ∧ (row f n a ∩ row f n b).Nonempty := by
  rcases m with ⟨b,rfl⟩ | ⟨k,rfl,avoid⟩
  · refine ⟨b,rfl,?_⟩
    obtain ⟨x,i,j⟩ := hit
    cases x with
    | nat k => exact ⟨k,nat_hood.mp i,nat_hood.mp j⟩
    | point c =>
      have e : a = b := (point_hood.mp i).symm.trans (point_hood.mp j)
      subst b
      obtain ⟨k,hk,l⟩ := infinite_tail_point (ha a.val a.property) (f a n)
      exact ⟨k,⟨hk,l⟩,hk,l⟩
  obtain ⟨x,i,j⟩ := hit
  exact (avoid a ((show x = nat k from j) ▸ i)).elim

theorem Ordinary.rows (h : Ordinary d (PsiSpace A)) (ha : ∀ a ∈ A, a.Infinite) :
    Rows d A := by
  classical
  intro f
  obtain ⟨F,fin,m,hit⟩ := h _ (canonical_covers f)
  have pre (n : ℕ) := (fin n).preimage (hood_injective f n).injOn
  refine ⟨fun n => (pre n).toFinset,fun a => (hit (point a)).mono ?_⟩
  rintro n ⟨V,mv,p,x,i,W,mw,j⟩
  rw [canonical_point mv p] at i
  obtain ⟨b,rfl,c⟩ := row_witness ha (m n mw) ⟨x,i,j⟩
  exact ⟨b,(pre n).mem_toFinset.mpr mw,c⟩

theorem Rows.ordinary (h : Rows d A) : Ordinary d (PsiSpace A) := by
  intro U c
  obtain ⟨V,f,mv,hv⟩ := c.refine_rows
  choose W mw hw using fun n k => c.2 n (nat k)
  obtain ⟨F,hF⟩ := h f
  refine ⟨fun n => V n '' (F n : Set A) ∪ W n '' Iic n,
    fun n => ((F n).finite_toSet.image _).union ((finite_Iic n).image _),?_,?_⟩
  · rintro n _ (⟨a,_,rfl⟩ | ⟨k,_,rfl⟩)
    · exact mv n a
    exact mw n k
  rintro (k|a)
  · apply hit_of_tail d k
    intro n hn
    exact ⟨_,mw n k,hw n k,nat k,hw n k,_,Or.inr (mem_image_of_mem _ hn),hw n k⟩
  refine (hF a).mono ?_
  rintro n ⟨b,m,x,j,l⟩
  exact ⟨_,mv n a,hv n a (point_hood.mpr rfl),nat x,hv n a (nat_hood.mpr j),_,
    Or.inl (mem_image_of_mem _ m),hv n b (nat_hood.mpr l)⟩

theorem ordinary_iff_rows (ha : ∀ a ∈ A, a.Infinite) :
    Ordinary d (PsiSpace A) ↔ Rows d A :=
  ⟨fun h => h.rows ha,Rows.ordinary⟩

end InfinitaryCombinatorics.TBE.PsiSpace.Stars
