import Formalizations.UniversalNull.GroundAtomic

/-! Boolean operations on the forcing codes of the original calculus.
Quantification is over every internal name. The name presentation
lemma supplies the reverse inclusion for the meet. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct
universe u

variable {B : Type u} [CompleteBooleanAlgebra B] {n : ℕ}

def CodeWeight (ρ : Env sg_structure.{u} n) (φ : Formula 1 (n+4)) (a : B) :=
  ∀ p : B, p ≠ ⊥ → (Code_d sg_structure (groundCarrier B) (groundOrder B)
    (groundLabel (⊥ : B)) φ ρ (groundLabel p) ↔ p ≤ a)

variable {ρ : Env sg_structure.{u} n} {φ ψ : Formula 1 (n+4)} {a b : B}

theorem CodeWeight.neg (h : CodeWeight ρ φ a) : CodeWeight ρ (neg_code_m φ) aᶜ := by
  intro p _
  rw [code_neg_l sg_structure sg_extensional,← ground_neg_iff]
  constructor
  · intro k q hq l m
    exact k (groundLabel q) (ground_below.mpr ⟨hq,l⟩) ((h q hq).mpr m)
  intro k t ht g
  obtain ⟨q,rfl,hq,l⟩ := below_labeled (p := p) ht
  exact k q hq l ((h q hq).mp g)

theorem CodeWeight.conj (h : CodeWeight ρ φ a) (k : CodeWeight ρ ψ b) :
    CodeWeight ρ (.conj φ ψ) (a ⊓ b) := by
  intro p hp
  exact (code_conj_l φ ψ ρ _).trans ((and_congr (h p hp) (k p hp)).trans le_inf_iff.symm)

theorem CodeWeight.imp (h : CodeWeight ρ φ a) (k : CodeWeight ρ ψ b) :
    CodeWeight ρ (imp_code_m φ ψ) (a ⇨ b) := by
  simpa only [imp_code_m,compl_inf,compl_compl,himp_eq,sup_comm] using (h.conj k.neg).neg

theorem CodeWeight.disj (h : CodeWeight ρ φ a) (k : CodeWeight ρ ψ b) :
    CodeWeight ρ (neg_code_m (.conj (neg_code_m φ) (neg_code_m ψ))) (a ⊔ b) := by
  simpa only [compl_inf,compl_compl] using (h.neg.conj k.neg).neg

theorem CodeWeight.all {θ : Formula 1 (n+5)} {v : Name B → B}
    (f : ∀ x : Name B, CodeWeight (ρ.push (groundName x)) θ (v x)) :
    CodeWeight ρ (all_code_m θ) (⨅ x, v x) := by
  intro p hp
  rw [code_all_l sg_structure sg_extensional]
  constructor
  · intro h
    exact le_iInf fun x => (f x p hp).mp (h _ (groundName_valid x))
  intro h t ht
  obtain ⟨x,rfl⟩ := groundName_onto (B := B) ht
  exact (f x p hp).mpr (h.trans (iInf_le v x))

theorem CodeWeight.ex {θ : Formula 1 (n+5)} {v : Name B → B}
    (f : ∀ x : Name B, CodeWeight (ρ.push (groundName x)) θ (v x)) :
    CodeWeight ρ (neg_code_m (all_code_m (neg_code_m θ))) (⨆ x, v x) := by
  simpa only [compl_iInf,compl_compl] using
    (CodeWeight.all (ρ := ρ) (v := fun x => (v x)ᶜ) fun x => (f x).neg).neg

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
