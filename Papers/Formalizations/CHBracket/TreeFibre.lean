import Formalizations.CHBracket.SplitLimit

/-!
# The continuous family of embeddings selected by fusion

An embedding indexed by an address sees only the earlier part of
that address. The modulus on the last coordinate is uniform.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Trees

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s : WithTop Λ}
  {H : Type} [Preorder H] {G : Segment D s H} {p : Step H} {q : H}

structure Fibre (s : WithTop Λ) where
  f : A Λ → X → X
  cont : Continuous (fun a : A Λ × X => f a.1 a.2)
  early : EarlyAt s f
  inj : ∀ x, Function.Injective (f x)
  lip : ∀ x {z w : X} {n}, Agree n z w → Agree n (f x z) (f x w)

namespace Reading
variable (R : Reading G p q)

theorem code_flat (n : ℕ) : Flat (fun a : A Λ × X => R.code a.1 a.2 n) := by
  induction n with
  | zero => exact flat_const root
  | succ n ih =>
    intro a
    have e := (continuous_fst.tendsto a).eventually ((R.info (R.code a.1 a.2 n)).1 _)
    have k := (continuous_snd.tendsto a).eventually (Agree.nhds a.2 (n+1))
    filter_upwards [ih a,e,k] with b h l d
    rw [code,code,h,d n n.lt_succ_self]
    simp only [expand,l]

theorem code_early (x y : A Λ) (h : SameBelow s x y) (z : X) (n) :
    R.code x z n = R.code y z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [code,code,ih]
    simp only [expand,(R.info _).2.1 x y h]

def fibre : Fibre s where
  f := R.real
  cont := by
    refine continuous_pi fun n => continuous_iff_continuousAt.mpr fun a => ?_
    exact continuousAt_const.congr ((R.code_flat (n+1) a).mono fun b e =>
      congrArg (fun u : WordCode => pad u.2 n) e.symm)
  early x y h := by
    funext z n
    exact congrArg (fun u : WordCode => pad u.2 n) (R.code_early x y h z (n+1))
  inj := R.inj
  lip := fun x => R.lip x

end Reading

end Trees

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
