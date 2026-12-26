import Formalizations.CHBracket.Relocate
import Formalizations.CHBracket.Index

/-!
# A small collection of templates for the mixed conditions

The ordinal entries are replaced by indices in a countable list.
The template remembers the order, possible repeated indices, and
the values on all reals. Smallness follows from inaccessibility.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable [OrderBot Λ] {Γ : Type} [LinearOrder Γ] [OrderBot Γ]
  {S T : Set Λ} {e : Λ → Γ} {p r : Iter Λ} {q t : Iter Γ}

abbrev Description :=
  (ℕ → ℕ → Prop) × (ℕ → Prop) × (ℕ → Prop) × (ℕ → OmegaOne → Prop) ×
  (A ℕ → A ℕ) × (A ℕ → ℕ → OmegaOne → ℕ → Prop)

def describe (p : Iter Λ) (s : ℕ → Λ) : Description :=
  (fun n m => s n < s m,fun n => s n = ⊥,fun n => s n ∈ p.supp,
    fun n ν => (s n,ν) ∈ p.dom,
    fun x n => p.f (Function.extend s x default) (s n),
    fun x n ν m => (p.pay (s n) ν (Function.extend s x default)).val = s m)

theorem has_list (p : Iter Λ) : ∃ s : ℕ → Λ, Controls p (range s) := by
  obtain ⟨S,ct,h⟩ := Controls.exists_countable p
  obtain ⟨s,rfl⟩ := ct.exists_eq_range ⟨_,h.zero⟩
  exact ⟨s,h⟩

def listOf (p : Iter Λ) := (has_list p).choose

theorem recorded (p : Iter Λ) : Controls p (range (listOf p)) :=
  (has_list p).choose_spec

omit [OrderBot Λ] [LinearOrder Λ] in
theorem restore {x : A Λ} {s : ℕ → Λ} {y : A ℕ} (h : ∀ n, x (s n) = y n) :
    EqOn x (Function.extend s y default) (range s) := by
  have f : y.FactorsThrough s := fun i j e => (h i).symm.trans ((congrArg x e).trans (h j))
  rintro _ ⟨i,rfl⟩
  exact (h i).trans (f.extend_apply _ i).symm

theorem same_description {s : ℕ → Λ} {t : ℕ → Γ} (a : Controls p (range s))
    (b : Controls q (range t)) (d : describe p s = describe q t)
    (rel : ∀ n, e (s n) = t n) : Moves p q (range s) e := by
  simp only [describe,Prod.mk.injEq,funext_iff,eq_iff_iff] at d
  obtain ⟨lt,zero,supp,dom,out,pay⟩ := d
  have place : Place (range s) e := by
    constructor
    · obtain ⟨n,hn⟩ := a.zero
      rw [← hn,rel]
      exact (zero n).mp hn
    rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩
    rw [rel,rel,lt]
  refine ⟨a,place,?_,?_,?_,?_⟩
  · ext i
    constructor
    · intro hi
      obtain ⟨n,rfl⟩ := b.supp hi
      exact ⟨s n,(supp n).mpr hi,rel n⟩
    rintro ⟨j,hj,rfl⟩
    obtain ⟨n,rfl⟩ := a.supp hj
    rw [rel]
    exact (supp n).mp hj
  · ext ⟨i,ν⟩
    constructor
    · intro h
      obtain ⟨n,rfl⟩ : i ∈ range t := b.supp (q.active _ h)
      exact ⟨(s n,ν),(dom n ν).mpr h,Prod.ext (rel n) rfl⟩
    rintro ⟨⟨j,μ⟩,hj,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨n,rfl⟩ : j ∈ range s := a.supp (p.active _ hj)
    rw [rel]
    exact (dom n μ).mp hj
  · rintro x y xy _ ⟨n,rfl⟩
    have r : ∀ k, y (t k) = (x ∘ s) k := fun k => by
      rw [← rel,← xy _ (mem_range_self k)]; rfl
    rw [rel]
    exact (a.outputs _ _ (restore (s := s) (y := x ∘ s) (fun _ => rfl)) (mem_range_self n)).trans
      ((funext (out (x ∘ s) n)).trans (b.outputs _ _ (restore r) (mem_range_self n)).symm)
  rintro x y xy _ ⟨n,rfl⟩ ν
  have r : ∀ k, y (t k) = (x ∘ s) k := fun k => by
    rw [← rel,← xy _ (mem_range_self k)]; rfl
  rw [rel,a.payments x _ (restore (s := s) (y := x ∘ s) (fun _ => rfl)),b.payments y _ (restore r)]
  obtain ⟨m,hm⟩ := a.values (s n) ν (Function.extend s (x ∘ s) default)
  rw [← hm,rel]
  exact ((pay (x ∘ s) n ν m).mp hm.symm).symm

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ)

include M in
theorem prod_small {X Y : Type} (x : #X < κ) (y : #Y < κ) : #(X × Y) < κ := by
  simpa only [mk_prod,lift_id] using mul_lt_of_lt M.unc.le x y

include M in
theorem description_small : #Description < κ := by
  have n := mk_nat.trans_lt M.unc
  have k := size_one.trans_lt M.large
  have two : (2 : Cardinal.{0}) < κ := by simpa using M.inaccessible.nat_lt 2
  have b : #Prop < κ := mk_Prop.trans_lt two
  have x : #X < κ := M.power_small n (mk_bool.trans_lt two)
  have a : #(A ℕ) < κ := M.power_small n x
  exact M.prod_small (M.power_small n (M.power_small n b)) <|
    M.prod_small (M.power_small n b) <| M.prod_small (M.power_small n b) <|
    M.prod_small (M.power_small n (M.power_small k b)) <|
    M.prod_small (M.power_small a a)
      (M.power_small a (M.power_small n (M.power_small k (M.power_small n b))))

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
