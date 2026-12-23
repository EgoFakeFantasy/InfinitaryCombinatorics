import Formalizations.UniversalNull.PackedNames

/-! Two simultaneous readings of a single truth value. At every
ultrafilter we use the full quotient of names. On a residual set of
Stone points we may also evaluate countably many tests pointwise. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

variable {B : Type u} [CompleteBooleanAlgebra B]

variable {P T : Viewer B → Prop} {v a b : B} {I : Type u} {J : Type}
    {R : (U : Viewer B) → U.model.Domain → Prop}

variable {F G : Point B → Prop}

def OnStone (P : Viewer B → Prop) (F : Point B → Prop) :=
  ∃ b, Reads b P ∧ ∀ᶠ w in residual (Point B), w b ↔ F w

theorem OnStone.visible (h : OnStone P F) : Visible P :=
  let ⟨b,k,_⟩ := h
  ⟨b,k⟩

theorem OnStone.eval (h : OnStone P F) :
    ∀ᶠ w in residual (Point B), w (valOf P) ↔ F w := by
  obtain ⟨b,k,g⟩ := h
  rw [value_eq k]
  exact g

theorem OnStone.under (h : OnStone P F) :
    Under v P ↔ ∀ᶠ w in residual (Point B), w v → F w := by
  rw [h.visible.under,← trace_residual_le]
  exact eventually_congr (h.eval.mono fun _ e => imp_congr_right fun _ => e)

theorem OnStone.from_read (h : Reads b P) : OnStone P (fun w => w b) :=
  ⟨_,h,Eventually.of_forall fun _ => Iff.rfl⟩

theorem OnStone.const {d : Prop} (h : ∀ U, P U ↔ d) : OnStone P (fun _ => d) := by
  classical
  by_cases a : d
  · exact ⟨⊤,fun U => (iff_of_true U.top a).trans (h U).symm,
      Eventually.of_forall fun w => by simp [a]⟩
  exact ⟨⊥,fun U => (iff_of_false U.bot a).trans (h U).symm,
    Eventually.of_forall fun w => by simp [a]⟩

theorem OnStone.congr (h : OnStone P F)
    (p : ∀ U, P U ↔ T U) (q : ∀ w, F w ↔ G w) : OnStone T G := by
  obtain ⟨b,k,e⟩ := h
  exact ⟨b,k.congr p,e.mono fun w g => g.trans (q w)⟩

theorem OnStone.neg (h : OnStone P F) :
    OnStone (fun U => ¬ P U) (fun w => ¬ F w) := by
  obtain ⟨b,k,e⟩ := h
  refine ⟨_,k.neg,?_⟩
  filter_upwards [e] with w g
  rw [map_compl']
  exact not_congr g

theorem OnStone.conj (h : OnStone P F) (l : OnStone T G) :
    OnStone (fun U => P U ∧ T U) (fun w => F w ∧ G w) := by
  obtain ⟨b,k,e⟩ := h
  obtain ⟨c,s,t⟩ := l
  refine ⟨_,k.conj s,?_⟩
  filter_upwards [e,t] with w g a
  rw [InfHomClass.map_inf]
  exact and_congr g a

theorem OnStone.imp (h : OnStone P F) (k : OnStone T G) :
    OnStone (fun U => P U → T U) (fun w => F w → G w) :=
  (h.conj k.neg).neg.congr (by simp) (by simp)

theorem OnStone.iff (h : OnStone P F) (k : OnStone T G) :
    OnStone (fun U => P U ↔ T U) (fun w => F w ↔ G w) :=
  ((h.imp k).conj (k.imp h)).congr (fun _ => iff_def.symm) (fun _ => iff_def.symm)

theorem OnStone.packet_all [Countable J] (f : J → Name B) {d : Point B → J → Prop}
    (h : ∀ x : Name B, Visible (fun U => R U (U.proj x)))
    (g : ∀ i, OnStone (fun U => R U (U.proj (f i))) (fun w => d w i)) :
    OnStone (fun U => ∀ x, U.model.mem x (U.proj (packet f)) → R U x)
      (fun w => ∀ i, d w i) := by
  let p (x : Name B) := valOf fun U => R U (U.proj x)
  have k (x) : Reads (p x) (fun U => R U (U.proj x)) := (h x).read
  refine ⟨_,RandomColumn.packet_all f (R := R) k,?_⟩
  filter_upwards [stone_all (p ∘ f),eventually_countable_forall.mpr fun i =>
    (g i).eval] with w e t
  exact e.trans (forall_congr' t)

theorem OnStone.packet_ex [Countable J] (f : J → Name B) {d : Point B → J → Prop}
    (h : ∀ x : Name B, Visible (fun U => R U (U.proj x)))
    (g : ∀ i, OnStone (fun U => R U (U.proj (f i))) (fun w => d w i)) :
    OnStone (fun U => ∃ x, U.model.mem x (U.proj (packet f)) ∧ R U x)
      (fun w => ∃ i, d w i) := by
  let p (x : Name B) := valOf fun U => R U (U.proj x)
  have k (x) : Reads (p x) (fun U => R U (U.proj x)) := (h x).read
  refine ⟨_,RandomColumn.packet_ex f (R := R) k,?_⟩
  filter_upwards [stone_exists (p ∘ f),eventually_countable_forall.mpr fun i =>
    (g i).eval] with w e t
  exact e.trans (exists_congr t)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
