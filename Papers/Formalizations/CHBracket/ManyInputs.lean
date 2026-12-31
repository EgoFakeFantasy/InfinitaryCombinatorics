import Formalizations.CHBracket.Localize
import Formalizations.CHBracket.Bounds

/-!
# Enough distinct outputs above every old input word

The compact parameter space supplies a common output length before
the ground fusion. The number of outputs demanded is allowed to
depend on the previous length and on the next front bound.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace FibreTests
variable {f : A Λ → X → X}

structure PerfectMap (f : A Λ → X → X) : Prop where
  co : Continuous fun z : A Λ × X => f z.1 z.2
  inj : ∀ x, Function.Injective (f x)
  lip : ∀ x n a b, Agree n a b → Agree n (f x a) (f x b)

def inputs {m N : ℕ} (a : Word m) (j : Fin N) : X :=
  prepend a (fun i => decide (j.val = i))

theorem inputs_inj {m : ℕ} (a : Word m) (N : ℕ) : Function.Injective (inputs (N := N) a) := by
  intro i j e
  have h := prepend.inj a e
  have k := congrFun h j.val
  exact Fin.ext (by simpa using k)

def table (f : A Λ → X → X) (m N l : ℕ) (x : A Λ) (a : Word m) : Finset (Word l) :=
  Finset.univ.image (fun i : Fin N => clip l (f x (inputs a i)))

omit [LinearOrder Λ] in
theorem table_flat (h : PerfectMap f) (m N l : ℕ) : Flat (table f m N l) := by
  refine flat_pi fun a => ?_
  have t : Flat (fun x => fun i : Fin N => clip l (f x (inputs a i))) :=
    flat_pi fun i => (clip_flat _).comp (h.co.comp (continuous_id.prodMk continuous_const))
  exact fun x => (t x).mono fun _ e => congrArg (fun g => Finset.univ.image g) e

omit [LinearOrder Λ] in
theorem length (h : PerfectMap f) (m N : ℕ) :
    ∃ l ≥ m, ∀ x a, N ≤ (table f m N l x a).card := by
  let I := Word m × {ij : Fin N × Fin N // ij.1 ≠ ij.2}
  have sep (a : I) : ∃ l, ∀ x, clip l (f x (inputs a.1 a.2.val.1)) ≠
      clip l (f x (inputs a.1 a.2.val.2)) := by
    let u (x : A Λ) := f x (inputs a.1 a.2.val.1)
    let v (x : A Λ) := f x (inputs a.1 a.2.val.2)
    have one (x : A Λ) (_ : x ∈ Set.univ) : ∃ i, True ∧ u x i ≠ v x i := by
      obtain ⟨i,k⟩ := Function.ne_iff.mp
        ((h.inj x).ne ((inputs_inj a.1 N).ne a.2.property))
      exact ⟨i,trivial,k⟩
    have cu : Continuous u := h.co.comp (continuous_id.prodMk continuous_const)
    have cv : Continuous v := h.co.comp (continuous_id.prodMk continuous_const)
    obtain ⟨l,k⟩ := Codec.bounded isClosed_univ cu cv (fun _ => True) one
    refine ⟨l,fun x eq => ?_⟩
    obtain ⟨i,e,_,d⟩ := k x (mem_univ _)
    exact d (Agree.of_clip eq i e)
  choose n hn using sep
  obtain ⟨k,hk⟩ := Finite.exists_le n
  refine ⟨max m k,le_max_left _ _,fun x a => ?_⟩
  let g (i : Fin N) : table f m N (max m k) x a :=
    ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have inj : Function.Injective g := by
    intro i j e
    by_contra ne
    let b : I := (a,⟨(i,j),ne⟩)
    exact hn b x ((Agree.of_clip (congrArg Subtype.val e)).shorten
      ((hk b).trans (le_max_right _ _))).clip_eq
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective g inj

def capacity (n m : ℕ) := width n * Fintype.card (Word (m+1))

omit [LinearOrder Λ] in
theorem levels (h : PerfectMap f) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ n x a,
      2 * capacity n (s n) ≤
        (table f (s n+1) (2 * capacity n (s n)) (s (n+1)) x a).card := by
  choose step grow many using fun n m => length h (m+1) (2 * capacity n m)
  let s := Nat.rec (motive := fun _ => ℕ) 0 step
  exact ⟨s,strictMono_nat_of_lt_succ fun n => grow n (s n),fun n => many n (s n)⟩

end FibreTests

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
