import Formalizations.CHBracket.Small

/-!
# Parameter tables for the first ultrapower

A template can be transported using a fixed ground condition and
two lists of its coordinates. This keeps every representative in the
selected collection of functions, including the exceptional indices.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {κ : Cardinal.{0}} [OrderBot (Stage κ)]

def transports (r : P κ) (s t : ℕ → Stage κ) (q : P κ) :=
  ∃ e, Moves r q (range s) e ∧ ∀ n, e (s n) = t n

def relocate (r : P κ) (s t : ℕ → Stage κ) : P κ :=
  if h : ∃ q, transports r s t q then h.choose else ⊤

theorem transported {r q : P κ} {s t : ℕ → Stage κ} (h : transports r s t q) :
    relocate r s t = q := by
  have k : ∃ q, transports r s t q := ⟨q,h⟩
  rw [relocate,dite_eq_left k]
  obtain ⟨e,a,u⟩ := k.choose_spec
  obtain ⟨d,b,v⟩ := h
  refine (a.congr (d := d) ?_).unique b
  rintro _ ⟨n,rfl⟩
  exact (u n).trans (v n).symm

namespace Hull

class Prepared (M : Hull κ) [OrderBot (Stage κ)] : Prop where
  stage : ∀ f : Stage κ → Stage κ, M.Good f ↔ f ∈ M.S
  lists : ∀ n, M.Allows (fun p : P κ => listOf p n)
  descriptions : M.Allows (fun p : P κ => describe p (listOf p))
  movePlan : ∀ (r : P κ) (s : ℕ → Stage κ), M.Collects (relocate r s)

variable (M : Hull κ)

theorem prepared : ∀ᶠ N in fine M.inaccessible, N.Prepared := by
  have n := mk_nat.trans_lt M.unc
  have a := (mk_ord_toType κ).le
  have p := M.iteration_size
  have list : ∀ᶠ N in fine M.inaccessible, ∀ n, N.Allows (fun r : P κ => listOf r n) :=
    fine_all _ n.le fun i => fine_map _ p _
  have shift : ∀ᶠ N in fine M.inaccessible,
      ∀ (r : P κ) (s : ℕ → Stage κ), N.Collects (relocate r s) :=
    fine_all _ p fun r => fine_all _ (M.function_size n a) fun s => fine_collect _ a _
  filter_upwards [fine_stage M.inaccessible,list,
    fine_map M.inaccessible p (fun r : P κ => describe r (listOf r)),shift] with N a b c d
  exact ⟨a,b,c,d⟩

theorem component_good [M.Prepared] (x : M.W) : M.Good (fun i => M.component i x) :=
  (Prepared.stage _).mpr (M.component_mem x)

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
