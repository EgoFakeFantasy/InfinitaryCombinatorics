import InfinitaryCombinatorics.PCF.OuterCutStack

/-!
# A strict common interpolant below the terminal endpoint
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
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (n+1))}
  {F : Section (fun l => finStep (k l) (n+1))}

open OrdinalProduct

/-- The terminal has true interval cofinality exceeding the size of
the test family. Every such family is bounded strictly inside, by an
actual section of the original row. -/
theorem IntervalScale.insert {I X : Type u} {A : I → Cardinal.{u}}
    {J : Ideal I} {F : Section A} {g : I → Ordinal.{u}}
    (p : IntervalScale J F g τ) (hx : #X < τ)
    (b : X → I → Ordinal.{u}) (hb : ∀ x, LtMod J (b x) g) :
    ∃ y : Section A, (J.Eventually fun i => F i < y i) ∧
      LtMod J (sectionOrd y) g ∧ ∀ x, LtMod J (b x) (sectionOrd y) := by
  obtain ⟨ht,_,s,hi,hf,he⟩ := p
  choose r hr using fun x => he.2 _ (hb x)
  obtain ⟨z,hz⟩ := strict_bound ht hx r
  exact ⟨s z,hf z,he.1 z,fun x => (hr x).trans (hi (hz x))⟩

/-- All preceding specified positive cuts have one common interpolant.
The same section works on every proper extension, so the marked
terminal is *not* the exact bound of this countable chain. -/
theorem OrderedCutAssembly.separator (w : OrderedCutAssembly k S i R e x Z H q s F)
    (p : FirstGapLadder k μ T i t d e c) (ha : ∀ j, ℵ₀ ≤ k j)
    (hj : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    ∃ y : Section (fun l => finStep (k l) (n+1)),
      ∀ U : Ideal (Point δ), U.IsProper → (K.fubini (innerCutLaw x)).Le U →
      (U.Eventually fun l => F l < y l) ∧
      LtMod U (sectionOrd y) (fun l => jointCutOrdinal Z H q (l,0)) ∧
      (∀ r : ℕ, LtMod U (fun l => jointCutOrdinal Z H q (l,r+1)) (sectionOrd y)) ∧
      ¬ ExactUpper U (fun (r : ULift.{u} ℕ) l => jointCutOrdinal Z H q (l,r.down+1))
        (fun l => jointCutOrdinal Z H q (l,0)) := by
  let J := K.fubini (innerCutLaw x)
  let b (r : ℕ) (l : Point δ) := jointCutOrdinal Z H q (l,r+1)
  have hb (r) : LtMod J (b r) (fun l => jointCutOrdinal Z H q (l,0)) :=
    J.eventually_mono (w.endpoints he r (r+1) (Nat.lt_succ_self r)) fun _ h =>
      h.1.trans h.2
  have hh : ℵ₀ < c 0 :=
    (ha i).trans_lt ((finStep_lt_omegaStep (k i) 0).trans
      ((finStep_lt_omegaStep (omegaStep (k i)) 0).trans p.higher))
  have hs : #(ULift.{u} ℕ) < c 0 := by simpa using hh
  obtain ⟨y,hy,hy',hy''⟩ := (w.outer_intervals p ha hj he).1.insert hs
    (fun r => b r.down) (fun r => hb r.down)
  refine ⟨y,fun U hu hl => ⟨hl _ hy,hl _ hy',fun r => hl _ (hy'' ⟨r⟩),?_⟩⟩
  intro hex
  obtain ⟨r,hr⟩ := hex.2 _ (hl _ hy')
  have hyb : LtMod U (b r.down) (sectionOrd y) := hl _ (hy'' r)
  exact hu.not_eventually_false (U.eventually_mono (U.eventually_and hr hyb)
    fun _ h => h.1.not_ge h.2.le)

end InfinitaryCombinatorics.PCF
