import InfinitaryCombinatorics.PCF.LowCutLayer

/-!
# A single assembly for all outer height selectors
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}

/-- All arrays and the address map are fixed before the laws or
selectors. Each inner ladder is taken in the original stationary set. -/
structure LowCutAssembly (k : Point δ → Cardinal.{u}) (S : Set (Point δ)) (i : Point δ)
    (R : ℕ) (e : ℕ → Point δ) (x : Point δ → ℕ → Point δ)
    (v : Point δ → ℕ → Point δ → Cardinal.{u}) (H : Point δ → Point δ → ℕ)
    (q : Point δ → Point δ) : Prop where
  outer : ∀ m, e m < i
  cofinal : ∀ l < i, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => l < j
  layers : ∀ j ∈ range e, LowCutLayer k S j R (x j) (v j) (H j)
  addr : ∀ l, q l ∈ range e
  cells : ∀ j ∈ range e, ((Ideal.finiteSet ℕ).pushforward (x j)).Eventually
    fun l => q l = j ∧ l ∉ range e

theorem FirstGapLadder.assemble {T : Set (Point δ)}
    (p : FirstGapLadder k μ T i t a e c)
    (hs : ∀ j ∈ T, ∃ f y d, LowCutLayer k S j R f y d) :
    ∃ x v H q, LowCutAssembly k S i R e x v H q := by
  classical
  letI : Nonempty (Point δ) := ⟨e 0⟩
  choose! x v H hl using hs
  have hz (m) := hl (e m) (p.sites m).1
  obtain ⟨q,hq,hcell⟩ := low_cut_owner (x := x) p.increasing
    (fun m => (Ideal.finiteSet ℕ).eventually_of_forall fun n => ((hz m).sites n).2)
    (fun m => (hz m).finalSeg)
  refine ⟨x,v,H,q,fun m => (p.sites m).2,p.finalSeg,?_,hq,?_⟩
  · rintro _ ⟨m,rfl⟩
    exact hz m
  rintro _ ⟨m,rfl⟩
  exact hcell m

noncomputable section

def innerCutLaw (x : Point δ → ℕ → Point δ) (j : Point δ) : Ideal (Point δ) :=
  (Ideal.finiteSet ℕ).pushforward (x j)

end

def cutSubstitute (v : Point δ → ℕ → Point δ → Cardinal.{u})
    (H : Point δ → Point δ → ℕ) (q : Point δ → Point δ)
    (m : Point δ → ℕ) (l : Point δ) : Cardinal.{u} :=
  cutProfile (v (q l)) (H (q l)) (m (q l)) l

end InfinitaryCombinatorics.PCF
