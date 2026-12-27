import Formalizations.CHBracket.World

/-!
# Reading open formulas on transitive sets

A test packages a formula together with a proved reading on external
sets. We use one syntax and semantics for the separation instances
and for transport to the target of the elementary embedding.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

structure Test (n : ℕ) where
  form : Formula 1 n
  closed : form.FreeClosed
  eval : World → (Fin n → Z) → Prop
  truth : ∀ (W : World) (ρ : Env W.M n), Formula.satisfies ρ form ↔ eval W (World.vals ρ)

namespace Test

variable {n : ℕ}

def mem (i k : Fin n) : Test n where
  form := .mem (.bound i) (.bound k)
  closed := ⟨rfl,rfl⟩
  eval _ ρ := ρ i ∈ ρ k
  truth W ρ := by rw [Formula.satisfies_mem_iff]; rfl

def eq (i k : Fin n) : Test n where
  form := Formula.extensionalEq (.bound i) (.bound k)
  closed := (Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨rfl,rfl⟩
  eval _ ρ := ρ i = ρ k
  truth W ρ := by
    rw [Formula.satisfies_extensionalEq_iff_eq W.theory.1]
    exact Subtype.ext_iff

def neg (p : Test n) : Test n where
  form := .neg p.form
  closed := p.closed
  eval W ρ := ¬ p.eval W ρ
  truth W ρ := by rw [Formula.satisfies_neg_iff,p.truth]

def both (p q : Test n) : Test n where
  form := .conj p.form q.form
  closed := ⟨p.closed,q.closed⟩
  eval W ρ := p.eval W ρ ∧ q.eval W ρ
  truth W ρ := by rw [Formula.satisfies_conj_iff,p.truth,q.truth]

def either (p q : Test n) : Test n where
  form := .disj p.form q.form
  closed := ⟨p.closed,q.closed⟩
  eval W ρ := p.eval W ρ ∨ q.eval W ρ
  truth W ρ := by rw [Formula.satisfies_disj_iff,p.truth,q.truth]

def thenP (p q : Test n) : Test n where
  form := .imp p.form q.form
  closed := ⟨p.closed,q.closed⟩
  eval W ρ := p.eval W ρ → q.eval W ρ
  truth W ρ := by rw [Formula.satisfies_imp_iff,p.truth,q.truth]

def equiv (p q : Test n) : Test n where
  form := .iff p.form q.form
  closed := ⟨p.closed,q.closed⟩
  eval W ρ := p.eval W ρ ↔ q.eval W ρ
  truth W ρ := by rw [Formula.satisfies_iff_iff,p.truth,q.truth]

def ex (p : Test (n+1)) : Test n where
  form := .existsE p.form
  closed := p.closed
  eval W ρ := ∃ x ∈ W.U, p.eval W (Fin.cons x ρ)
  truth W ρ := by
    rw [Formula.satisfies_exists_iff]
    simp only [p.truth,World.vals_push]
    exact ⟨fun ⟨x,h⟩ => ⟨_,x.property,h⟩,fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩⟩

def all (p : Test (n+1)) : Test n where
  form := .forallE p.form
  closed := p.closed
  eval W ρ := ∀ x ∈ W.U, p.eval W (Fin.cons x ρ)
  truth W ρ := by
    rw [Formula.satisfies_forall_iff]
    simp only [p.truth,World.vals_push]
    exact ⟨fun h x hx => h ⟨x,hx⟩,fun h x => h _ x.property⟩

/-- Use a simpler reading after an absoluteness argument. -/
def read (p : Test n) (v : World → (Fin n → Z) → Prop)
    (h : ∀ W ρ, (∀ i, ρ i ∈ W.U) → (p.eval W ρ ↔ v W ρ)) : Test n where
  form := p.form
  closed := p.closed
  eval := v
  truth W ρ := (p.truth W ρ).trans (h W _ fun i => (ρ.bound i).property)

def schema (p : Test (n+1)) : UnarySchema n :=
  ⟨.of_open p.form p.closed⟩

theorem denote (p : Test (n+1)) {W : World} (ρ : Env W.M n) (x : W.M.Domain) :
    p.schema.denote ρ x ↔ p.eval W (Fin.cons x.val (World.vals ρ)) := by
  rw [UnarySchema.denote_iff,schema,Definitional.ClosedFormula.erase_of_open,p.truth,
    World.vals_push]

end Test

variable {n : ℕ} {W V : World} {A : Z}

theorem Elementary.iff (e : Elementary W V) (p : Test n) (ρ : Fin n → Z)
    (h : ∀ i, ρ i ∈ W.U) : p.eval W ρ ↔ p.eval V (e.j ∘ ρ) := by
  have v := e.transfer p.form (World.env ρ h)
  rw [p.truth,p.truth] at v
  exact v

theorem World.separate (a : A ∈ W.U) (p : Test (n+1)) (ρ : Fin n → Z)
    (h : ∀ i, ρ i ∈ W.U) :
    ZFSet.sep (fun x => p.eval W (Fin.cons x ρ)) A ∈ W.U := by
  obtain ⟨s,hs⟩ := W.separation p.schema (env ρ h) ⟨A,a⟩
  suffices ZFSet.sep (fun x => p.eval W (Fin.cons x ρ)) A = s.val from this ▸ s.property
  apply ZFSet.ext
  intro x
  rw [ZFSet.mem_sep]
  by_cases hx : x ∈ W.U
  · exact ((hs ⟨x,hx⟩).trans (and_congr_right' (p.denote _ _))).symm
  exact iff_of_false (fun z => hx (down a z.1)) (fun t => hx (down s.property t))

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
