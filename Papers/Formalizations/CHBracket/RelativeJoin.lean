import Formalizations.CHBracket.RelativeFace

/-!
# Pasting all the successors in a family

All children have the same base and agree up to the protected
coordinate. Only a locally constant choice of child is needed.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

namespace Family
open Plan
variable {n : ℕ} {S T : Finset Γ} {g : Guard Γ} {p q r : Family D E ⊤}
  {w v : Γ → Word n} {k : Γ}

variable [WellFoundedLT Γ]

theorem join_fork (y : Family D E k) (b : Word n → Family D E ⊤)
    (sub : ∀ w, Family.Pure (S,n) (p.part {k} (fun _ => w)) (b w))
    (common : ∀ w, (b w).cut k = y) :
    ∃ q, Family.Pure (insert k S,n) p q ∧ q.cut k = y ∧
      ∀ u : Γ → Word n, q.part (insert k S) u ≤ (b (u k)).part S u := by
  have base (w) : (b w).base = y.base := congrArg Family.base (common w)
  have l : y.base ≤ p.base := (base default).ge.trans (sub default).choose
  have le (w) : (b w).base ≤ p.base := (sub w).choose
  have eq (x w) : pull (le w) x = pull l x := by
    apply p.base.chart.inj
    rw [apply_pull,apply_pull,base]
  have pure (x w) : Plan.Pure (S,n) ((p.tail (pull l x)).part {k} (fun _ => w))
      ((b w).tail x) := by
    rw [← eq _ w]
    exact (sub w).tail x
  have cut (x w) : ((b w).tail x).cut k = y.tail x :=
    congrArg (fun a : Family D E k => a.tail x) (common w)
  let F (x) : Fork (p.tail (pull l x)) k n :=
    ⟨fun w => (b w).tail x,fun w => (pure _ _).sub,fun w v => (cut x w).trans (cut x v).symm⟩
  have co : Continuous fun a : A Λ × A Γ => (F a.1).join.f a.2 := by
    refine continuous_iff_continuousAt.mpr fun a => ?_
    refine ((b (which k n a.2)).cont.continuousAt (x := a)).congr ?_
    exact ((digit_flat k n).comp continuous_snd a).mono fun z h =>
      show ((b (which k n a.2)).tail z.1).f z.2 = ((b (which k n z.2)).tail z.1).f z.2 from by
        rw [show which k n z.2 = which k n a.2 from h]
  have fl (i ν) : Flat fun a : A Λ × A Γ => (F a.1).join.pay i ν a.2 := by
    intro a
    filter_upwards [(digit_flat k n).comp continuous_snd a,(b (which k n a.2)).flat i ν a]
      with z h e
    change ((b (which k n z.2)).tail z.1).pay i ν z.2 = _
    rw [show which k n z.2 = which k n a.2 from h]
    exact e
  let q : Family D E ⊤ :=
    { base := y.base
      tail := fun x => (F x).join
      supp := fun x z => congrArg Set.iUnion (funext fun w => (b w).supp x z)
      dom := fun x z => congrArg Set.iUnion (funext fun w => (b w).dom x z)
      cont := co
      flat := fl }
  refine ⟨q,⟨l,fun x => (F x).join_pure (pure x)⟩,
    Family.ext rfl (funext fun x => ((F x).cut_join default).trans (cut x default)),fun u => ?_⟩
  exact (le_same (q := q.part (insert k S) u) (p := (b (u k)).part S u)
    (base _).symm).mpr fun x => (F x).join_part u

end Family

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
