import InfinitaryCombinatorics.PCF.OwnerColour

/-!
# Every allowed two-axis law has an exact lift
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
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}

/-- The paired projection constraint is literal equality of ideals.
We impose no independence between the two axes. -/
theorem LowCutAssembly.colour_lift (z : LowCutAssembly k S i R e x v H q)
    (hp : P.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le (P.pushforward Prod.fst)) :
    (P.fubini (ownerSlice x)).IsProper ∧
    ((P.pushforward Prod.fst).fubini (innerCutLaw x)).Le (P.fubini (ownerSlice x)) ∧
    (P.fubini (ownerSlice x)).pushforward (fun l => (q l,ownerColour x H q l)) = P := by
  have hl : (P.pushforward Prod.fst).Eventually (range e) :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self)
  have w : SplitLaw P (ownerSlice x) {p | p.1 ∈ range e}
      (fun l => (q l,ownerColour x H q l)) :=
    ⟨hp,hl,
      fun _ _ => Ideal.finiteSet_isProper.pushforward _,
      fun p h' => z.colour p.1 h' p.2⟩
  refine ⟨w.proper_flat,?_,w.project⟩
  intro A hA
  change P.Eventually fun p => (ownerSlice x p).Small A
  exact P.eventually_mono
    (show P.Eventually fun p => (innerCutLaw x p.1).Small A from hA)
    fun p h' => ownerSlice_le x p A h'

end InfinitaryCombinatorics.PCF
