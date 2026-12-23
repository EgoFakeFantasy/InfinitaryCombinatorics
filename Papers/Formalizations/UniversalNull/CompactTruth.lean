import Formalizations.UniversalNull.BirthCode

/-! Boolean truth of membership in a compact tree. No pruning
hypothesis is needed. Both the code and the real may be names. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]

abbrev CompactTree (M : Type u) := ∀ n : ℕ, (Fin n → Bool) → M

def pushTree (e : CompleteLatticeHom M N) (K : CompactTree M) : CompactTree N :=
  fun n s => e (K n s)

def disagreeBit (t : Bool) (v : M) : M := if t then vᶜ else v

def inTree (K : CompactTree M) (x : ℕ → M) : M :=
  ⨅ n, ⨅ s : Fin n → Bool, K n s ⊔ ⨆ i, disagreeBit (s i) (x i)

theorem inTree_map (e : CompleteLatticeHom M N) (K : CompactTree M) (x : ℕ → M) :
    e (inTree K x) = inTree (pushTree e K) (e ∘ x) := by
  simp only [inTree,pushTree,Function.comp_apply,_root_.map_iInf,_root_.map_iSup,
    SupHomClass.map_sup,disagreeBit,apply_ite e,map_compl']

theorem agree_compl {v x y : M} (h : v ⊓ x = v ⊓ y) : v ⊓ xᶜ = v ⊓ yᶜ := by
  have e (a : M) : v ⊓ (v ⊓ a)ᶜ = v ⊓ aᶜ := by
    rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  rw [← e x,h,e]

theorem inTree_agree {v : M} {x y : ℕ → M}
    (h : ∀ i, v ⊓ x i = v ⊓ y i) (K : CompactTree M) :
    v ⊓ inTree K x = v ⊓ inTree K y := by
  have eq (t : Bool) (i) : v ⊓ disagreeBit t (x i) = v ⊓ disagreeBit t (y i) := by
    cases t
    · exact h i
    exact agree_compl (h i)
  simp only [inTree,inf_iInf,inf_sup_left,inf_iSup_eq,eq]

def restrictBits (n : ℕ) (x : Bits) : Fin n → Bool := fun i => x i

def branches (K : CompactTree M) (w : Point M) : Set Bits :=
  {x | ∀ n, w (K n (restrictBits n x))}

theorem branches_compact (K : CompactTree M) (w : Point M) : IsCompact (branches K w) := by
  have e : branches K w = ⋂ n, restrictBits n ⁻¹' {s | w (K n s)} := by
    ext x; rw [mem_iInter]; rfl
  rw [e]
  apply IsClosed.isCompact
  refine isClosed_iInter fun n => ?_
  have h : IsClosed {s : Fin n → Bool | w (K n s)} :=
    isOpen_compl_iff.mp (isOpen_discrete _)
  exact h.preimage (continuous_pi fun i => continuous_apply i.val)

theorem branches_push (e : CompleteLatticeHom M N) (K : CompactTree M) (w : Point N) :
    branches (pushTree e K) w = branches K (stonePull e.toBoundedLatticeHom w) := rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
