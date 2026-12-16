import InfinitaryCombinatorics.PCF.ProperReaders

/-!
# One colouring fixed before the two-axis ideal is chosen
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

noncomputable section

/-- Cap a repeated pairing code, using the inverse of the owner's
actual ladder at the inner site. -/
def ownerColour (x : Point δ → ℕ → Point δ) (H : Point δ → Point δ → ℕ)
    (q : Point δ → Point δ) (l : Point δ) : ℕ :=
  min (Nat.unpair (Function.invFun (x (q l)) l)).1 (H (q l) l + 1)

end

def ownerSlice (x : Point δ → ℕ → Point δ) (p : Point δ × ℕ) : Ideal (Point δ) :=
  (Ideal.finiteSet ℕ).pushforward fun m => x p.1 (Nat.pair p.2 m)

theorem ownerSlice_le (x : Point δ → ℕ → Point δ) (p : Point δ × ℕ) :
    (innerCutLaw x p.1).Le (ownerSlice x p) := by
  have ht : Function.Injective (Nat.pair p.2) := by
    intro m n he
    simpa only [Nat.unpair_pair,Prod.mk.injEq,true_and] using congrArg Nat.unpair he
  intro A hA
  have hfin : {m | A (x p.1 m)}.Finite := hA
  have hf : ((Nat.pair p.2) ⁻¹' {m | A (x p.1 m)}).Finite := hfin.preimage ht.injOn
  exact hf

theorem LowCutAssembly.colour (z : LowCutAssembly k S i R e x v H q)
    (j) (hj : j ∈ range e) (r : ℕ) :
    (ownerSlice x (j,r)).Eventually fun l => (q l,ownerColour x H q l) = (j,r) := by
  have y := z.layers j hj
  have hat : (innerCutLaw x j).Eventually fun l => q l = j ∧ r < H j l :=
    (innerCutLaw x j).eventually_and
      ((innerCutLaw x j).eventually_mono (z.cells j hj) (fun _ h' => h'.1))
      (y.sweep.1 r)
  have ht : (ownerSlice x (j,r)).Eventually fun l => q l = j ∧ r < H j l :=
    ownerSlice_le _ _ _ hat
  apply (Ideal.finiteSet ℕ).eventually_mono
    (show (Ideal.finiteSet ℕ).Eventually fun m =>
      q (x j (Nat.pair r m)) = j ∧ r < H j (x j (Nat.pair r m)) from ht)
  intro m hm
  change (q (x j (Nat.pair r m)),ownerColour x H q (x j (Nat.pair r m))) = (j,r)
  unfold ownerColour
  rw [hm.1,Function.leftInverse_invFun y.increasing.injective _,Nat.unpair_pair]
  exact congrArg (fun n => (j,n)) (min_eq_left (hm.2.le.trans (Nat.le_succ _)))

end InfinitaryCombinatorics.PCF
