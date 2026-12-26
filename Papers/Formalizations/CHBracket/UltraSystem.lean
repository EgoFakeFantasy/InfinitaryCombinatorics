import Formalizations.CHBracket.First
import Formalizations.CHBracket.Shape

/-!
# Exact systems modulo a κ-complete ultrafilter

Given prescribed restrictions of a family, exactness is applied at
the indices where the inequalities hold. No completeness of the
comparison homomorphism is needed.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ)
  {I : Type} [LinearOrder I] (S : System.{0} I) {i j : I}

abbrev UStage (i : I) := Germ M.U (S.P i)

def proj (l : i ≤ j) (p : M.UStage S j) : M.UStage S i := p.map (S.cut l)

theorem proj_apply (l : i ≤ j) (f : Stage κ → S.P j) :
    M.proj S l (f : M.UStage S j) = (fun a => S.cut l (f a) : M.UStage S i) := rfl

theorem proj_mono (l : i ≤ j) : Monotone (M.proj S l) := by
  intro p q
  refine Germ.inductionOn₂ p q (fun f g h => ?_)
  exact Germ.coe_le.mpr ((Germ.coe_le.mp h).mono fun _ h => (S.proj l).mono h)

theorem exact (ex : S.Exact) (l : i ≤ j) (p : M.UStage S j) (q : M.UStage S i)
    (h : q ≤ M.proj S l p) : ∃ t ≤ p, M.proj S l t = q := by
  obtain ⟨f,rfl⟩ := M.representatives p
  obtain ⟨g,rfl⟩ := M.representatives q
  rw [M.proj_apply,Germ.coe_le] at h
  have aux (a) : ∃ t ≤ f a, g a ≤ S.cut l (f a) → S.cut l t = g a := by
    by_cases ok : g a ≤ S.cut l (f a)
    · obtain ⟨t,le,e⟩ := ex l _ _ ok
      exact ⟨t,le,fun _ => e⟩
    exact ⟨f a,le_rfl,fun e => (ok e).elim⟩
  choose t le cut using aux
  exact ⟨(t : M.UStage S j),Germ.coe_le.mpr (Eventually.of_forall le),
    Germ.coe_eq.mpr (h.mono cut)⟩

def upper (ex : S.Exact) : System.{0} I where
  P := M.UStage S
  ord _ := inferInstance
  cut l := M.proj S l
  proj := by
    intro i j l
    refine ⟨M.proj_mono S l,fun q => ?_,fun p q h => ?_⟩
    · obtain ⟨g,rfl⟩ := M.representatives q
      choose f hf using fun a => (S.proj l).dense (g a)
      exact ⟨(f : M.UStage S j),Germ.coe_le.mpr (Eventually.of_forall hf)⟩
    obtain ⟨s,le,k⟩ := M.exact S ex l p q h
    exact ⟨s,le,k.le⟩
  refl := by
    intro i p
    obtain ⟨f,rfl⟩ := M.representatives p
    exact Germ.coe_eq.mpr (Eventually.of_forall fun a => S.refl (f a))
  comp := by
    intro i j k l m p
    obtain ⟨f,rfl⟩ := M.representatives p
    exact Germ.coe_eq.mpr (Eventually.of_forall fun a => S.comp l m (f a))

theorem upper_exact (ex : S.Exact) : (M.upper S ex).Exact := M.exact S ex

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
