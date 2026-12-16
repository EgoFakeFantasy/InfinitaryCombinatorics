import InfinitaryCombinatorics.PCF.FirstBlockTransfer

/-!
# Below-base rows from any prescribed late scale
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
  {v : ℕ → Point δ → Cardinal.{u}} {A : Point δ × ℕ → Cardinal.{u}}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {H g : Point δ → ℕ}

/-- Each horizontal level reads a distinct positive successor of the
source. Every coordinate, including exceptional ones, is regular and
strictly below its own base. -/
structure LowCutRows (k : Point δ → Cardinal.{u}) (i : Point δ) (R : ℕ)
    (e : ℕ → Point δ) (v : ℕ → Point δ → Cardinal.{u}) : Prop where
  regular : ∀ r j, (v r j).IsRegular
  low : ∀ r j, v r j < k j
  large : ∀ r, ∀ ρ < k i, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => ρ < v r j
  actual : ∀ r, HasTrueCofinality (frame (v r) ((Ideal.finiteSet ℕ).pushforward e))
    (length (finStep (k i) (R+r+1)))

/-- For every fixed late scale take all the profiles on that very
scale. No model or ladder change is used. -/
theorem SimultaneousFirstBlock.on_scale (w : SimultaneousFirstBlock k μ S i t a R e c b)
    (n : ℕ)
    {s : Point (c (n+1)) → Section (fun j => finStep (k j) (a+n+1))}
    (p : RowScale ((Ideal.finiteSet ℕ).pushforward e) s) :
    ∃ v, LowCutRows k i R e v ∧ ∀ r, ∃ z g,
      Order.cof (Iio z) = finStep (k i) (R+r+1) ∧
      ScaleCut ((Ideal.finiteSet ℕ).pushforward e) s z g ∧ v r = fun j => (g j).cof := by
  classical
  have h (r : ℕ) := (w.cuts _ (Ideal.finiteSet_isProper.pushforward e)
    (fun _ h => h) n (R+r) (Nat.le_add_right _ _)).profiles s p
  choose z hz using fun r => stationary_meets_club (h r) IsClub.univ
  choose g hg using fun r => (hz r).1.2
  exact ⟨fun r j => (g r j).cof,⟨fun r j => ((hg r).2.1 j).1,
    fun r j => ((hg r).2.1 j).2,fun r => (hg r).2.2.1,fun r => (hg r).2.2.2⟩,
    fun r => ⟨z r,g r,(hz r).1.1,(hg r).1,rfl⟩⟩

end InfinitaryCombinatorics.PCF
