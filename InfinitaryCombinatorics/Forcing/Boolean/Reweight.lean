import InfinitaryCombinatorics.Forcing.Boolean.Soundness
import Mathlib.Order.Hom.CompleteLattice

/-! Surjective complete homomorphisms preserve the full interpretation.
Surjectivity on weights gives surjectivity on names, including all the
witnesses appearing in unbounded quantifiers. -/

noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC.SetTheory Definitional.Project
universe u
variable {B C : Type u} {n s : Nat}

def Name.reweight (f : B → C) : Name B → Name C
  | mk I g w => mk I (fun i => (g i).reweight f) (fun i => f (w i))

theorem Name.reweight_surjective {f : B → C} (hf : Function.Surjective f) :
    Function.Surjective (reweight f) := by
  intro y
  induction y with
  | mk I g w ih =>
    choose t ht using ih
    choose v hv using fun i => hf (w i)
    exact ⟨mk I t v, by rw [reweight]; exact congrArg₂ (mk I) (funext ht) (funext hv)⟩

def Assignment.reweight (f : B → C) (ρ : Assignment B n) : Assignment C n :=
  ⟨fun i => (ρ.bound i).reweight f, fun i => (ρ.free i).reweight f⟩

theorem Assignment.reweight_push (f : B → C) (ρ : Assignment B n) (x : Name B) :
    (ρ.push x).reweight f = (ρ.reweight f).push (x.reweight f) := by
  unfold Assignment.reweight Assignment.push
  apply congrArg₂ Assignment.mk _ rfl
  funext i
  cases i using Fin.cases <;> rfl

theorem reweight_term (f : B → C) (ρ : Assignment B n) (t : Term n) :
    (term ρ t).reweight f = term (ρ.reweight f) t := by
  cases t <;> rfl

variable [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] (f : CompleteLatticeHom B C)

theorem reweight_eqv (x y : Name B) :
    f (Name.eqv x y) = Name.eqv (x.reweight f) (y.reweight f) := by
  induction x generalizing y with
  | mk I g w ih =>
    cases y
    simp only [Name.reweight, Name.eqv_mk, Name.weight, Name.child, Name.idx,
      map_inf, map_iInf, map_iSup, himp_eq, map_sup, map_compl', ih]

theorem reweight_mem (x y : Name B) :
    f (Name.mem x y) = Name.mem (x.reweight f) (y.reweight f) := by
  cases y
  simp only [Name.mem, Name.reweight, Name.weight, Name.child, Name.idx, map_iSup,
    map_inf, reweight_eqv]

theorem reweight_value (hf : Function.Surjective f) (p : Formula s n) (ρ : Assignment B n) :
    f (value ρ p) = value (ρ.reweight f) p := by
  have onto := Name.reweight_surjective hf
  induction p with
  | falsum => rw [value, value, map_bot]
  | truth => rw [value, value, map_top]
  | mem x y => rw [value, value, reweight_mem, reweight_term, reweight_term]
  | atom sym _ ts =>
    cases sym with
    | extensionalEq => rw [value, value, reweight_eqv, reweight_term, reweight_term]
    | subset =>
      rw [value, value, map_iInf]
      simp only [himp_eq, map_sup, map_compl', reweight_mem, reweight_term]
      exact onto.iInf_comp fun x =>
        Name.mem x (term (ρ.reweight f) (ts 1)) ⊔ (Name.mem x (term (ρ.reweight f) (ts 0)))ᶜ
  | neg p ih => rw [value, value, map_compl', ih]
  | conj p q hp hq => rw [value, value, map_inf, hp, hq]
  | disj p q hp hq => rw [value, value, map_sup, hp, hq]
  | imp p q hp hq => rw [value, value, himp_eq, himp_eq, map_sup, map_compl', hp, hq]
  | iff p q hp hq =>
    rw [value, value]
    simp only [himp_eq, map_inf, map_sup, map_compl', hp, hq]
  | forallE p ih =>
    rw [value, value, map_iInf]
    simp only [ih, Assignment.reweight_push]
    exact onto.iInf_comp fun x => value ((ρ.reweight f).push x) p
  | existsE p ih =>
    rw [value, value, map_iSup]
    simp only [ih, Assignment.reweight_push]
    exact onto.iSup_comp fun x => value ((ρ.reweight f).push x) p

theorem sentence_value (t : Sentence) (ρ : Assignment B 0) :
    value ρ t.formula = sentence B t := by
  have e (U : Point B) : U.holds (value ρ t.formula) ↔ U.holds (sentence B t) := by
    rw [← U.truth, ← U.sentence_iff, Structure.satisfiesSentence_iff]
    exact ⟨fun h _ => (Formula.closed_env_l _ t.freeClosed (Subsingleton.elim _ _)).mp h,
      fun h => (Formula.closed_env_l _ t.freeClosed
        (ρ := ⟨Fin.elim0, (U.env ρ).free⟩) (Subsingleton.elim _ _)).mp (h _)⟩
  exact le_antisymm (le_of_points fun U => (e U).mp) (le_of_points fun U => (e U).mpr)

theorem reweight_sentence (hf : Function.Surjective f) (t : Sentence) :
    f (sentence B t) = sentence C t := by
  let ρ : Assignment B 0 := ⟨Fin.elim0, fun _ => Classical.choice inferInstance⟩
  exact (reweight_value f hf t.formula ρ).trans (sentence_value t _)

end InfinitaryCombinatorics.Forcing.Boolean
