import Formalizations.CHBracket.ClosedCode

/-!
# A continuous family of embeddings with one fixed palette

After thinning the ground forcing, the entire embedding is read
jointly in the ground and tail parameters. The palette is then made
fixed by one further ground restriction.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Codec
variable {I C : Type} [LinearOrder I] {π : ℕ → I} {J : Z → Z}

omit [LinearOrder Λ] in
theorem joint_cont {u : A Λ → Code C} (flat : ∀ n, Flat (fun x => u x n)) :
    Continuous (fun z : A Λ × Z => val (u z.1) z.2) := by
  have bit (n) : Flat (fun z : A Λ × Z => dig (u z.1) z.2 n) := by
    intro z
    filter_upwards [(flat n).comp continuous_fst z,
      (clip_flat (n+1)).comp continuous_snd.fst z,
      (clip_flat (n+1)).comp continuous_snd.snd z] with y e l h
    simp only [dig,show u y.1 n = u z.1 n from e,show clip (n+1) y.2.1 = clip (n+1) z.2.1 from l,
      show clip (n+1) y.2.2 = clip (n+1) z.2.2 from h]
  have co (n) : Continuous (fun z : A Λ × Z => dig (u z.1) z.2 n) :=
    continuous_iff_continuousAt.mpr fun z =>
      continuousAt_const.congr ((bit n z).mono fun _ e => e.symm)
  exact (continuous_pi fun n => (co n).fst).prodMk (continuous_pi fun n => (co n).snd)

variable [OrderBot Λ] [WellFoundedLT Λ] {D : Λ → Type} [∀ i, Inhabited (D i)]

theorem parametric [WellFoundedLT I] [Countable I] [Finite C] (fair : Fair π)
    {f : A Λ → Z → Z → C} (read : Joint f) (p : Full D) :
    ∃ q, ∃ l : q ≤ p, ∃ J : A Λ → Z → Z, ∃ d : C × C,
      Continuous (fun z : A Λ × Z => J z.1 z.2) ∧
      (∀ x, Iterated π (J x)) ∧ (∀ x, Tame (J x)) ∧
      ∀ x a b, Match a b → f (Plan.pull l x) (J x a) (J x b) = d.1 ∨
        f (Plan.pull l x) (J x a) (J x b) = d.2 := by
  have total (x) : ∃ u, Relation π f x u := exists_valid fair (read.reads x)
  obtain ⟨r,l,u,flat,t⟩ := Witness.on_addresses p total (stable π read)
  have hf : Flat fun x => palette (u x) :=
    fun x => (flat 0 x).mono fun _ e => congrArg (fun v : Row C 0 => v.2.2.2) e
  obtain ⟨q,k,eq⟩ := r.uniform _ hf default
  refine ⟨q,k.trans l,fun x => val (u (Plan.pull k x)),palette (u default),
    (joint_cont flat).comp (((Plan.tri_pull k).cont.comp continuous_fst).prodMk continuous_snd),
    fun x => (t _).1,fun _ => tame _,fun x a b h => ?_⟩
  rw [Plan.pull_comp k l,← eq x]
  exact (t _).2.2.2 a b h

end Codec

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
